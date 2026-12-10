# The conflict-indicator constraints exclude exactly the conflicting column pairs

For a
complete binary matrix `E`, binary indicators `B(p, q, a, b)` with, for every pair of columns
`p, q` and every row `c`, `B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`) exist iff no two columns show all of `(0,1)`, `(1,0)` and `(1,1)`.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP formulation”, Eqs. (7)–(10) and the remark that `p` and `q` conflict iff the three indicators sum to `3`, https://doi.org/10.1186/s12859-020-03736-7.
