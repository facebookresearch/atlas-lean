# Hazard representation on a bounded habitat

Let `A` be a habitat of finite positive area
`|A|`, `λ ≥ 0`, `θ ≠ 0`, and `κ` transition laws of the lineage pair on `A` started from
positions `x₀, y₀` (generator `pairGeneratorOn A`, any probability parental laws). With `Z`
uniform on `A`, independent of the lineages, for `t ≥ 0`
`log Pr(T₀ > t) = -∫_0^t E[λ |A| u₀² exp(-(‖X_u - Z‖² + ‖Y_u - Z‖²) / (2θ²)) | T₀ > u] du`,
where the inner expectation over `Z` is `uniformPairHitProbability` (the source's Eq. (26),
with the factor `|A|` that its Eqs. (5), (8) and (10) require).

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.3, Eqs. (25)–(26); Section 2, Eqs. (5), (8) and (10).
