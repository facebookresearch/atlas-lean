# Weighted age profile

If `n` solves the age-of-infection model on `[0, T]` with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, `0 ≤ t ≤ T`, and
`a ↦ n(t, a) w(a)` is integrable on `(0, ∞)`, then
`∫_0^∞ n(t, a) w(a) da = ∫_0^t inflow τ n s · w(t - s) ds + ∫_0^∞ x₀ g(c) w(c + t) dc`.
