# Burden

Explicit tumour burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`, that is,
`x₀ exp(logBurden)`. For `p₁ > 0`, `lam > 0`, `s₁ ≥ 0` and `x₀ > 0`,
`tumour_burden_exponential_kill` states (not proved here) that it is the unique solution of
the radiation-kill equation on `[0, ∞)` with `x(0) = x₀`.
