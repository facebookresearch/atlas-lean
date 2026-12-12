# Mutant Replication

Random replication in the cell where a mutation arises: the probability that a wild-type
cell (`n` wild-type copies) ends up with `m` mutant copies among `2n` when exactly one of its `n`
replications, the `(ℓ + 1)`-th with `ℓ` uniform on `{0, …, n - 1}`, yields a mutant copy, after
which the urn goes on from one mutant copy among `n + ℓ + 1` to `2n` copies. Dewan and Uecker
(2025, Appendix A) obtain this law as the limit for small mutation rates; it is
`(2n + (n - 1) m) / (n m (m + 1)) · C(n, m) / C(2n - 1, m)` for `1 ≤ m ≤ n`, the replication
factor of their Eq. (5) (`mutantReplication_eq`).
