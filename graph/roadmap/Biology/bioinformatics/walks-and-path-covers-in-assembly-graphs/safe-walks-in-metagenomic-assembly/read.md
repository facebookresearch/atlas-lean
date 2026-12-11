# Uncorrupted reads

`read ω i = (sequenceOf ω).extract (ω.2 i) (ω.2 i + L)`: the letters
of `X` at the `0`-based positions `T i, …, T i + L - 1`, the read `R_i = X[T_i, T_i + L - 1]` of
the source with `1`-based start `T_i = T i + 1` (all of `X` when `L > n`).

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2, the uncorrupted reads `R_i = X [T_i, T_i + L - 1]`.
