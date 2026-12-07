# Stationary-state function of the replicator dynamics with strategy-dependent delays

For
payoffs `a, b, c, d` and delays `τ_C, τ_D`, with `U_C(x) = a x + b (1 - x)` and
`U_D(x) = c x + d (1 - x)`, it is
`F(x) = (τ_C - τ_D)⁻¹ log (U_C(x) / U_D(x)) + 1 - U_D(x) ^ (τ_C / (τ_C - τ_D)) /`
`U_C(x) ^ (τ_D / (τ_C - τ_D))`. It is defined for all real arguments, with Lean's conventions
`y / 0 = 0`, `Real.log 0 = 0` and `Real.log y = Real.log |y|`, and Lean's real powers
(`Real.rpow`); the formula of the source is the case `τ_C ≠ τ_D` and `U_C(x), U_D(x) > 0`.

## Sources

- J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.B, equation (13).
