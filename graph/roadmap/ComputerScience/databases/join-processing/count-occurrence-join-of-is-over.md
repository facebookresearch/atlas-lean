# Product law for exact-schema inputs

If every tuple of `r` is over the schema `S`, every
tuple of `s` is over the schema `S'`, and the tuple `w` is over `S ∪ S'`, then the multiplicity
of `w` in `occurrenceJoin r s` is the multiplicity of `w.restrict S` in `r` times the
multiplicity of `w.restrict S'` in `s`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`.
