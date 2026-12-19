//! Reconstruct places that rustc split with `CopyForDeref` in elaborated MIR.
//!
//! A statement like `*tuple.1 = x` can become `_tmp = noretag read tuple.1; *_tmp = x`.
//! The copy only reads the pointer; we put the dereference back on `tuple.1`. This also
//! applies to shared references and boxes, and to reads of pointer metadata.
//!
//! The use may also be in the terminator of the block (e.g. an argument of a call, like the
//! `add_with_overflow` call of `*tuple.1 += x`), and a copy that is never used is removed (optimized
//! MIR, which is what we get for dependencies such as the standard library, has some).
use std::ops::ControlFlow;

use crate::ids::IndexVec;
use crate::transform::TransformCtx;
use crate::transform::ctx::UllbcPass;
use crate::ullbc_ast::*;

#[derive(Default)]
struct CopyInfo {
    assignment: Option<(StmtLoc, Place)>,
    use_loc: Option<StmtLoc>,
    /// Whether this local is used in any way that doesn't allow the merging we want.
    invalid: bool,
}

#[derive(Visitor)]
struct UseCollector<'a> {
    body: &'a ExprBody,
    copies: &'a mut IndexVec<LocalId, CopyInfo>,
    has_candidate: bool,
    current_st: Option<StmtLoc>,
}

impl VisitBody for UseCollector<'_> {
    fn visit_place(&mut self, place: &Place) -> ControlFlow<Self::Break> {
        if let Some((subplace, ProjectionElem::Deref | ProjectionElem::PtrMetadata)) =
            place.as_projection()
            && let Some(local) = subplace.as_local()
        {
            let info = &mut self.copies[local];
            if let Some(loc) = self.current_st
                && (info.use_loc.is_none() || info.use_loc == self.current_st)
            {
                info.use_loc = self.current_st;
                // We skip replacing into a statement (or terminator) that moves out of the local
                // the pointer was read from, to avoid cases like:
                //   tmp = noretag copy pair._0
                //   out = (move pair._0, copy (*tmp))
                let source_local = match &info.assignment {
                    Some((_, source)) => source.local_id(),
                    None => None,
                };
                let mut check = |operand: &Operand| {
                    if let Operand::Move(moved) = operand {
                        info.invalid |= source_local.is_none() || moved.local_id() == source_local;
                    }
                };
                if loc.statement < self.body.body[loc.block].statements.len() {
                    self.body[loc].dyn_visit_in_body(&mut check);
                } else {
                    self.body.body[loc.block]
                        .terminator
                        .dyn_visit_in_body(&mut check);
                }
            } else {
                info.invalid = true;
            }
            // Don't visit the local.
            return ControlFlow::Continue(());
        }

        if let Some(local) = place.as_local() {
            // If we get to here then this is an invalid use.
            self.copies[local].invalid = true;
        }
        self.visit_inner(place)
    }

    fn visit_ullbc_statement(&mut self, st: &Statement) -> ControlFlow<Self::Break> {
        if let StatementKind::Assign(dest, rvalue) = &st.kind
            && let Some(local) = dest.as_local()
            && let Some(loc) = self.current_st
        {
            let info = &mut self.copies[local];
            if info.assignment.is_some() {
                info.invalid = true;
            } else if let Rvalue::Use(
                Operand::Copy(source, _) | Operand::Read(source),
                WithRetag::No,
            ) = rvalue
                && (matches!(source.ty().kind(), TyKind::Ref(..)) || source.ty().is_box())
                && !info.invalid
            {
                info.assignment = Some((loc, source.clone()));
                self.has_candidate = true;
            } else {
                info.invalid = true;
            }
            self.visit(rvalue)
        } else {
            self.visit_inner(st)
        }
    }
}

pub struct Transform;

impl UllbcPass for Transform {
    fn transform_body(&self, _ctx: &mut TransformCtx, body: &mut ExprBody) {
        let mut copies: IndexVec<LocalId, CopyInfo> =
            body.locals.locals.map_ref(|_| CopyInfo::default());

        // Look for locals that are assigned exactly once with a non-retagging copy. A local is
        // eligible only if every use is beneath a dereference or a metadata projection.
        let mut collector = UseCollector {
            body,
            copies: &mut copies,
            has_candidate: false,
            current_st: None,
        };
        collector.visit(&body.locals); // Look for uses in type annotations
        for (block, data) in body.body.iter_enumerated() {
            for (statement, st) in data.statements.iter().enumerate() {
                collector.current_st = Some(StmtLoc::new(block, statement));
                collector.visit(st);
            }
            // A use in the terminator is located after the last statement.
            collector.current_st = Some(StmtLoc::new(block, data.statements.len()));
            collector.visit(&data.terminator);
            collector.current_st = None;
        }
        if !collector.has_candidate {
            return;
        }

        // Inlining the source is safe only if nothing can change it between the
        // pointer read and its use. Nops do not affect that ordering.
        let uninterrupted = |body: &ExprBody, before: StmtLoc, after: StmtLoc| {
            before.block == after.block
                && before.statement < after.statement
                && body.body[before.block].statements[before.statement + 1..after.statement]
                    .iter()
                    .all(|st| st.kind.is_nop())
        };
        let mut replacements: IndexMap<LocalId, Place> = IndexMap::new();
        let mut removed: Vec<StmtLoc> = Vec::new();
        for (local, info) in copies.iter_enumerated() {
            if info.invalid {
                continue;
            }
            let Some((assignment, source)) = &info.assignment else {
                continue;
            };
            match info.use_loc {
                Some(use_loc) if uninterrupted(body, *assignment, use_loc) => {
                    replacements.insert(local, source.clone());
                }
                // Never used: the copy is dead.
                None if !body.locals.is_return_or_arg(local) => {}
                _ => continue,
            }
            body[*assignment].kind = StatementKind::Nop;
            removed.push(*assignment);
        }
        // Remove the statements we turned into nops, so that later passes which look at the
        // next statement (e.g. the assert of an overflow check) see through them.
        removed.sort_by_key(|loc| std::cmp::Reverse((loc.block, loc.statement)));
        for loc in removed {
            let statements = &mut body.body[loc.block].statements;
            if statements[loc.statement].comments_before.is_empty() {
                statements.remove(loc.statement);
            }
        }
        if replacements.is_empty() {
            return;
        }

        body.body.dyn_visit_in_body_mut(|place: &mut Place| {
            // Keep the projection and replace only its base; the visitor reaches
            // inner projections on its own.
            if let PlaceKind::Projection(proj) = &mut place.kind
                && let (subplace, ProjectionElem::Deref | ProjectionElem::PtrMetadata) = &mut **proj
                && let Some(local) = subplace.as_local()
                && let Some(source) = replacements.get(local)
            {
                *subplace = source.clone();
            }
        });
    }
}
