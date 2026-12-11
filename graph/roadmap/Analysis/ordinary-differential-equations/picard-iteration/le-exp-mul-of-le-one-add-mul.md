# Exponential bound from a recursion up to `N`

Let `u : ℕ → ℝ`, `L h δ : ℝ` and `N : ℕ`
with `0 ≤ L h`, `0 ≤ δ` and `0 ≤ u 0`. If `u (k + 1) ≤ (1 + L h) u k + δ` for every `k < N`,
then `u k ≤ exp (L h k) (u 0 + k δ)` for every `k ≤ N`. Mathlib's `discrete_gronwall` needs
the recursion at every index from its start; here it is assumed only for `k < N`, as for a mesh
on a finite horizon.
