# Waiting time for `k` mutations in the mixed regime

**Waiting time for `k` mutations in the mixed regime** (Theorem 4 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with
`2 ≤ l < k`, and let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})`. Then for every `t > 0`,
`P(σ_k > β_l t) → exp(-γ_d^{l-1} (d!)^{l-1} t^{(l-1)d+l} / ((l-1)d+l)!)` (`nucleationLimit`).

## Sources

- B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates", J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 4.
