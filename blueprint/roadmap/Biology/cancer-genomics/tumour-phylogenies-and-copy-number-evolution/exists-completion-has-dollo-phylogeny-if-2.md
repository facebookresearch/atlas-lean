# Dollo(k) completions through the conflict-indicator constraints

For an incomplete binary
matrix `M` with finitely many cells and mutations and any `k`, `M` has a completion with a
Dollo(k) phylogeny iff some completion `E` of the extended matrix `M_e` admits binary indicators
`B(p, q, a, b)` with, for all extended columns `p, q` and cells `c`,
`B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`), and the inferred genotypes `F(c, m) = E[c, m⁺] - ∑ₗ E[c, m⁻ₗ]` satisfy
`F(c, m) = M[c, m]` on known entries and `F(c, m) ≥ 0` on missing ones.

## Sources

- S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, Proposition 1 and “The ILP formulation”, Eqs. (4) and (7)–(10), https://doi.org/10.1186/s12859-020-03736-7.
