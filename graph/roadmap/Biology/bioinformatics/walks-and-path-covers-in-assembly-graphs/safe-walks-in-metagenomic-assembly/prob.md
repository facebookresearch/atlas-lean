# Uniform probability of a set of outcomes

For a set `S` of outcomes,
`prob S = Nat.card S / Fintype.card (Outcome α n L N)`, the fraction of the pairs `(X, T)` of a
sequence and read starts that lie in `S`, as a real number (`0` when there are no outcomes).

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2 (`X` uniform on `Σⁿ`, and the starts `T_i` i.i.d. uniform in `{1, 2, …, n - L + 1}`).
