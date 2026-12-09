# Dollo(k) completions by reduction to perfect phylogeny on the extended matrix

For an
incomplete binary matrix `M` with finitely many cells and mutations and any `k`, `M` has a
completion `M*` with a Dollo(k) phylogeny iff the extended matrix `M_e` has a completion `M_e*`
with a directed perfect phylogeny such that, with `F(c, m) = M_e*[c, m⁺] - ∑ₗ M_e*[c, m⁻ₗ]`,
`F(c, m) = M[c, m]` whenever `M[c, m] ∈ {0, 1}` and `F(c, m) ≥ 0` whenever `M[c, m]` is
missing.

## Sources

- S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, Proposition 1, https://doi.org/10.1186/s12859-020-03736-7.
