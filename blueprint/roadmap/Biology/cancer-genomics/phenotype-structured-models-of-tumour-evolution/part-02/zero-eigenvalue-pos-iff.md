# Linearization at zero

In the leukaemic stem cell model (`Model`: maturation speed `ρd > 0`,
net division rate `b > 0`, return rate `α(x, A)` and activation rate `ω(y)` continuous, positive,
strictly decreasing in `A` and in `y`, and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), with
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, the eigenvalue `λ` of the problem
linearized at zero, the root of `charFun ρd b ω(0) α(·, 0)`, is positive exactly when `ℛ > 1`.

## Sources

- Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Propositions 5.3 and 5.5.
