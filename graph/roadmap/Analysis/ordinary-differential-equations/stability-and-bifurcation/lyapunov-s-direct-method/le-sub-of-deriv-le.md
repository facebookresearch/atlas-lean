# A uniform bound on derivatives on the nonnegative half-line gives a linear drop

Let
`f w : ℝ → ℝ` and `c s t : ℝ` with `0 ≤ s ≤ t`. If `f` has derivative `w τ` within `[0, ∞)` at every
`τ ≥ 0`, and `w τ ≤ -c` for `τ ∈ [s, t]`, then `f t ≤ f s - c (t - s)`.

## Sources

- derived here (a case of Mathlib's `image_le_of_deriv_right_le_deriv_boundary`).
