# Coalescence rate on a bounded habitat

Events on `A` occur at total rate `λ|A|`, so the
pair coalescence rate is the event rate times the per-event probability, which is `λ` times the
integral of the hit-probability product over `A`:
`λ|A| E[u₀² exp(-(‖x - Z‖² + ‖y - Z‖²)/(2θ²))] = λ ∫_A p(x, z) p(y, z) dz`, for a
habitat `A` with `0 < |A| < ∞` (the source's habitat is a rectangle).

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 2, Eqs. (5), (8) and (10).
