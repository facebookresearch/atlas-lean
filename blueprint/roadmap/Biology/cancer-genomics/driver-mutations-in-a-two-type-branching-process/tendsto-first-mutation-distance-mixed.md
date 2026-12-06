# Distance between first mutations in the mixed regime

**Distance between first mutations in the mixed regime** (Theorem 6 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with `l ≥ 2`,
let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})` and `μ_{l+1} ≪ μ_{l+2} ≪ ⋯` (equation (11)), and let
`l ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

## Sources

- B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates", J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 6.
