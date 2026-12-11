# Switching time of the single-switch control

For a function `x : ℝ → ℝ` (in the source,
the uncontrolled susceptible trajectory `x(t; σ₀, x₀, y₀)`), a time `t*` is a switching time when
either `x(0) ≤ 1 / (σ₀ (1 - e^{-γ T}))` and `t* = 0`, or `x(0) > 1 / (σ₀ (1 - e^{-γ T}))`,
`t* ∈ (0, T)` and `x(t*) = 1 / (σ₀ (1 - e^{-γ (T - t*)}))`. The thresholds are
`switchingThreshold`, with its convention `1 / 0 = 0`.

## Sources

- Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (21)–(22).
