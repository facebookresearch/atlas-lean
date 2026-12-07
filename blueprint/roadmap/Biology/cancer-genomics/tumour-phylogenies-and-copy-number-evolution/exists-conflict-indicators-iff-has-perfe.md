# Conflict indicators and directed perfect phylogenies

A complete binary matrix `E` with
finitely many rows and columns admits binary indicators `B(p, q, a, b)` with, for all columns
`p, q` and rows `c`, `B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`) iff it has a directed perfect phylogeny.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model of evolution” (directed perfect phylogeny iff no conflicting pair of columns) and “The ILP formulation”, Eqs. (7)–(10), https://doi.org/10.1186/s12859-020-03736-7.
