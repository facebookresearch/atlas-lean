# Lyapunov's indirect method on `ℝ × ℝ`

Let `F : ℝ × ℝ → ℝ × ℝ` vanish at `z₀` and have at
`z₀` the derivative `L`, with `L (u, v) = (a u + b v, c u + d v)` for all `u, v`. If the matrix
`!![a, b; c, d]` is Hurwitz (every complex eigenvalue has negative real part), then `z₀` is locally
exponentially stable for `z' = F(z)`: there are `r, C, α > 0` such that every forward solution
with `‖z(0) - z₀‖ < r` satisfies `‖z(t) - z₀‖ ≤ C e^{-α t} ‖z(0) - z₀‖` for all `t ≥ 0` (sup norm).
Only differentiability of `F` at `z₀` is assumed, and the conclusion concerns the forward solutions
that exist; it does not assert that there are any.

## Sources

- derived here, from the exponential estimate of the indirect method for vector fields on the coordinate space `ℝ²` and the invariance of local exponential stability under a linear change of coordinates.
