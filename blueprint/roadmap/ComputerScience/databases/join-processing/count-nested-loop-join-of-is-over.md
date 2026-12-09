# Multiplicities of nested-loop join

If the tuples of `r` are over `S`, those of `s`
over `S'`, and `w` is over `S ∪ S'`, then the number of occurrences of `w` in the output is
`r.count (w.restrict S) * s.count (w.restrict S')`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`.
