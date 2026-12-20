# Positivity under a linear lower bound on the derivative

Let `u u' : ℝ → ℝ` and `k : ℝ`,
with `u` having derivative `u' t` within `[0, ∞)` at every `t ≥ 0`. If `u' t ≥ -k u t` for every
`t ≥ 0` and `u 0 > 0`, then `u t > 0` for every `t ≥ 0`.

## Sources

- derived here from Mathlib's Grönwall inequality `le_gronwallBound_of_liminf_deriv_right_le`, applied to `-u`.
