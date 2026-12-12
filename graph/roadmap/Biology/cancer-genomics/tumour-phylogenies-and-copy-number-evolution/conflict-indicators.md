# Conflict-indicator constraints of the ILP

Binary indicators `B(p, q, a, b)` for the
configurations `(a, b) ∈ {(0,1), (1,0), (1,1)}` of a pair of columns `p, q` of a complete
binary matrix `E` satisfy, for every row `c`,
`B(p, q, 0, 1) ≥ E[c, q] - E[c, p]` (Eq. (7)), `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]` (Eq. (8)),
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` (Eq. (9)), and
`B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2` (Eq. (10)). The value `B(p, q, 0, 0)` does
not occur in the constraints.

## Sources

- S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP formulation”, Eqs. (7)–(10), https://doi.org/10.1186/s12859-020-03736-7.
