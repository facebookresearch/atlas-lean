# The imitation–environment coevolutionary dynamics

At a state `y : Fin 2 → ℝ` with
cooperator frequency `x = y 0` and environmental state `n = y 1`, for an imitation function
`g : ℝ → ℝ`, imitation intensity `β`, relative speed `ε` of the environment and ratio `θ` of
enhancement to degradation rates,

`ẋ = x (1 - x) (g(β (π_C - π_D)) - g(β (π_D - π_C)))`,
  `ṅ = ε n (1 - n) (-1 + (1 + θ) x)`,

with `π_C = payoffC x n` and `π_D = payoffD x n`.

## Sources

- introduced here, generalizing the imitation–environment coevolutionary model of Liu, Cao and Wu (2022), Section 2, Eq. (2), which they state for payoffs with `R₀ > T₀`, `S₀ > P₀`, `R₁ < T₁` and `S₁ < P₁`, states `x, n ∈ [0, 1]`, an imitation function `g` with values in `[0, 1]`, positive, strictly increasing and continuously differentiable, `β ≥ 0` and `ε, θ > 0`.
