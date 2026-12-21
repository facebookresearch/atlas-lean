# A bound on derivatives on the nonnegative half-line gives a Lipschitz bound in time

Let `E`
be a real normed space, `f f' : ℝ → E` and `M s t : ℝ` with `0 ≤ s ≤ t`. If `f` has derivative
`f' τ` within `[0, ∞)` at every `τ ≥ 0`, and `‖f' τ‖ ≤ M` for `τ ≥ 0`, then
`‖f t - f s‖ ≤ M (t - s)`.

## Sources

- derived here (a case of Mathlib's `norm_image_sub_le_of_norm_deriv_right_le_segment`).
