# No malformed output tuples

If every tuple of `r` is over the schema `S` and every tuple
of `s` is over the schema `S'`, then a tuple `w` that is not over `S ∪ S'` has multiplicity
zero in `occurrenceJoin r s`. Needs `[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`.
