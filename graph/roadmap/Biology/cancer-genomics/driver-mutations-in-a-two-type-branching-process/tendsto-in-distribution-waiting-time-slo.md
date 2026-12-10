# Waiting time for `k` mutations under slow mutation

**Waiting time for `k` mutations under slow mutation** (Theorem 1 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≪ α / N^{(d+1)/d}`. Let `k ∈ ℕ`
and `c i ∈ (0, ∞]` with `μ_i / μ_1 → c i` for every `i ∈ {1, …, k}`. Let `W 1, …, W k` be
independent random variables under a probability measure `P'`, `W i` exponential of rate
`c i` (`expMeasure`) when `c i < ∞` and `W i = 0` when `c i = ∞`. Then `N μ_1 σ_k` converges in
distribution to `W 1 + ⋯ + W k`.

## Sources

- B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates", J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 1.
