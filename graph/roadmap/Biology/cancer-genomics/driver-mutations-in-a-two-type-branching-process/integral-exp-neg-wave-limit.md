# Laplace transform of the wave limits

Let the rates satisfy `Rates.Valid`. Let
`V : ℕ → Ω → ℝ` and sub-σ-fields `F k ≤ mΩ` under a probability measure `P` be such that `V 0`
is exponential with rate `λ_0 / a_0`, and for every `k` and every `θ ≥ 0` the conditional
Laplace transform of `V (k + 1)` given `F k` is
`E(e^{-θ V_{k+1}} | F k) = exp(-c_{h,k+1} u_{k+1} V_k θ^{α_{k+1}})` almost surely. Then for every
`k` and every `θ ≥ 0`, `E e^{-θ V_k} = (1 + c_{θ,k} μ_k θ^{λ_0 / λ_k})^{-1}`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Theorem 7 and Eq. (17) (Eq. (11) for `k = 1`).
