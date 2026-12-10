# Explicit limits for the birth–death process

Let `a > 0` be the rate of the
exponential lifetimes, `ν > 0` the mutation rate and `u` a birth–death offspring law,
`u_0 + u_2 = 1` with `u_0 < u_2`; let `p = u_0 / u_2`, `q = 1 - p` and `λ = growthRate a u`.
Then:

1. the extinction probability `P(Ω_∞ᶜ)` under `noiseLaw u` is `p`;
2. conditioned on survival, `Y = martingaleLimit a u` has the exponential law of rate `q`
   (mean `1 / q`);
3. for `noiseLaw u`-almost every `ω` that survives and every `j ≥ 1`,
   `e^{-λ t} S_j(t) → (ν q Y / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` and
   `S_j(τ_N) / N → (ν q / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` (`bdSfsConstant p j`), while
   `e^{-λ t} M(t) → (ν Y / λ) ψ(p)` and `M(τ_N) / N → (ν / λ) ψ(p)`, with `ψ(0) = 1` and
   `ψ(p) = -q ln q / p` for `0 < p < 1` (`bdBurdenConstant p`).

## Sources

- E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565, arXiv:2307.03346, Section 2.2 (`p = u_0 / u_2`) and Corollary 1, Eqs. (13)–(17).
