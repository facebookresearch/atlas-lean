# Solution of the controlled behavioral-feedback SIR model

For a control `u : ℝ → ℝ`,
the curves `x` and `y` are continuous on `[0, ∞)`, `x t` lies in `[0, 1]` (the domain of `b`)
for every `t ≥ 0`, and at every `t ≥ 0` they have the right derivatives
`x' = -(1 - u) (b(x) / (1 + a y)) x y` and `y' = (1 - u) (b(x) / (1 + a y)) x y - γ y`.
