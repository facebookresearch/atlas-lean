# Multiplicities in the occurrence join, untyped tuples

For all multisets `r` and `s`
of tuples and every tuple `w`, the multiplicity of `w` in `occurrenceJoin r s` is the number of
pairs of occurrences `(t, u)` in `r ×ˢ s` with `t` and `u` compatible and `merge t u = w`. No
schema hypothesis is needed. Needs `[Fintype A]` and `[DecidableEq D]`.
