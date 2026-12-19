//@ charon-args=--mir=optimized
// Optimized MIR (what we get for dependencies such as std) splits `*self.filled += n` into
// `noretag` pointer reads, one of them dead and one used by the `add_with_overflow` call. The
// reads must be put back so that the addition becomes `panic.+` on `*(*self).filled`.
pub struct Cursor<'a> {
    filled: &'a mut usize,
}

impl<'a> Cursor<'a> {
    pub fn add_filled(&mut self, n: usize) {
        *self.filled += n;
    }
}

pub fn move_other(pair: (&mut usize, usize), x: usize) -> usize {
    *pair.0 += x;
    pair.1
}
