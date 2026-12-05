# The hitting time of a large size is the deterministic approximation up to `o(1)`

Let
`a > 0` be the rate of the exponential lifetimes and `u` an offspring law with mean
`m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k` summable), and let
`λ = growthRate a u = a (m - 1)` and `Y = martingaleLimit a u ω`. Then for `noiseLaw u`-almost
every `ω` that survives,
`τ_N - λ⁻¹ ln(N / Y) → 0` as `N → ∞`, where `λ⁻¹ ln(N / Y)` is the time `t_N` at which
`Y e^{λ t} = N`.

## Sources

- E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565, arXiv:2307.03346, Eq. (4) and Proposition 1, Eq. (8).
