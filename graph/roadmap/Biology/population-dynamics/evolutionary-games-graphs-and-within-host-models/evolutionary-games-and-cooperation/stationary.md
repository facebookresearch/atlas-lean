# Stationary frequencies are zeros of `F`, and populations there grow at the rate `λ`

Let
`τ_C, τ_D ≥ 0` with `τ_C ≠ τ_D`, and let `xbar ∈ (0, 1)` have positive payoffs
`U_C(xbar) = a xbar + b (1 - xbar) > 0` and `U_D(xbar) = c xbar + d (1 - xbar) > 0`. If a solution
(for any history) has frequency `x(t) = xbar` for every `t ≥ 0`, then `F(xbar) = 0` for the
stationary-state function `F` (`stationaryFunction`), and with the growth rate
`λ = (τ_C - τ_D)⁻¹ log (U_C(xbar) / U_D(xbar))` (`growthRate`) there are `m > 0` and `M` with
`m e^{λ t} ≤ |p(t)| ≤ M e^{λ t}` for every `t ≥ 0`. In particular `|p(t)| → ∞` (exponential
growth) when `λ > 0`, and `p(t) → 0` (extinction) when `λ < 0`.

## Sources

- J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equations (10)–(13) and the remark after Proposition 2, which derive `F(x̄) = 0` for an exponential `p`; here `p` is any solution, and `e^{-λ t} p(t)` is periodic with period `|τ_C - τ_D|`.
