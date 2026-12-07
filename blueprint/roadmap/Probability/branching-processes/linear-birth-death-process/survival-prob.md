# Survival Prob

Kendall's survival probability `1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)`. The integral is a
lower Lebesgue integral in `ℝ≥0∞`, so the expression is `0` when the integral diverges. For rates
continuous on `[s, ∞)` with `d ≥ 0` there, it is the limit of `1 - p t 0` as `t → ∞` for every
solution `p` of the forward equations from one individual at time `s`
(`IsForwardSolution.tendsto_one_sub`).
