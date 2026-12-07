# One DIMINISH step for linear odds below the top

Let `r` be continuous and concave on
`[0, 1]` with `r(0) = 0`, `1 < U ≤ γ`, `λ > 0`, `Δ ≥ 0` with positive residual
`e^{-Δ} λ - (1 - e^{-Δ}) > 0`, and `odds r p = p/λ` for `p ∈ (0, U]`. Let
`Ȳ(p) = topOdds (1 - e^{-Δ}) e^{-Δ} p (odds r p)`, `r̄ = curveOfOdds U Ȳ`, `q̄ = 1/(1 + Ȳ(U))`,
`F = Pr_r[value < U]` and `F̄ = Pr_r̄[value < U]`. Then `r̄` is concave and continuous on `[0, 1]`
with `r̄(0) = 0`; `q̄ ∈ [0, 1]` maximizes `r̄` and `r̄(q̄) = U q̄`; `Pr_r̄[value ≥ U] = q̄`;
`F̄/(1 - F̄) = U Y/(e^{-Δ} U - (1 - e^{-Δ}) Y)` with `Y = odds r U`;
`F̄ = U F/(U e^{-Δ} + (U - 1) F (1 - e^{-Δ}))`; `1 + U/Ȳ(U) = e^{-Δ} (1 + U/Y)`;
`q̄ ≤ sellQuantile r U`; `1 ≤ ∂₊r̄` on `(0, q̄)`; and `∂₊r̄ ≤ γ` on `(0, 1)`.
Linear odds through `U` are a hypothesis, not a conclusion about the support of the old law.
In particular the theorem does not say its old sales above `U` are zero.

Lemma 16(2) of Jin et al. gives `q̄_i ≤ q_i` at the unchanged monopoly price `v̄_i = v_i`.
Here the old quantile is taken at the specified `U`, which need not be the old monopoly price.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Algorithm 3 and Lemma 16(2).
