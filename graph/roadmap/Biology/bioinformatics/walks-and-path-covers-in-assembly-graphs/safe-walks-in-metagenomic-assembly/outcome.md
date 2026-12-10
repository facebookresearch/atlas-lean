# Outcomes of shotgun sequencing

`Outcome α n L N` is the type of pairs `(X, T)` of a
sequence `X : Fin n → α` and `0`-based starting positions `T : Fin N → Fin (n - L + 1)` of `N`
reads of length `L` (natural subtraction: for `L > n` the only start is `0`).

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2 (the sequence `X ∈ Σⁿ` and the starting positions `T_i` of the reads in `{1, 2, …, n - L + 1}`).
