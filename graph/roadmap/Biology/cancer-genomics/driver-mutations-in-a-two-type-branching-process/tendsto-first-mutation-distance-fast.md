# Distance between first mutations when later mutations are fast

**Distance between first mutations when later mutations are fast** (Theorem 5 of the
source). Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a
spatial mutation model under the probability measure `P` (`IsSpatialMutationModel`) whose rates
increase asymptotically (`AsympIncreasing`, equation (2)), let `μ_2 ≪ μ_3 ≪ μ_4 ≪ ⋯`
(equation (10)), and let `μ_1 ≫ α / N^{(d+1)/d}` and `μ_2 ≫ (N μ_1)^{d+1} / α^d`. Let
`1 ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

## Sources

- B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates", J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 5.
