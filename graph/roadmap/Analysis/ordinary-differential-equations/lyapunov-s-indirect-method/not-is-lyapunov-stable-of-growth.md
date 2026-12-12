# Instability from a growing coordinate

Let `f : ℝ^ι → ℝ^ι` (sup norm), `xs : ℝ^ι`, `i` a
coordinate and `ρ, c > 0`. Suppose that `c * y i ≤ f y i` for every `y` with `‖y - xs‖ < ρ` and
`0 < y i`, and that for every `r > 0` some forward solution `x` of `x' = f(x)` has
`‖x 0 - xs‖ < r` and `0 < x 0 i`. Then `xs` is not Lyapunov stable: while such a solution stays
within `ρ` of `xs`, its `i`-th coordinate is at least `x 0 i * exp (c * t)`, so it leaves that
ball.

## Sources

- derived here, from `mul_exp_le_of_hasDerivAt` and `not_isLyapunovStable_of_escape`.
