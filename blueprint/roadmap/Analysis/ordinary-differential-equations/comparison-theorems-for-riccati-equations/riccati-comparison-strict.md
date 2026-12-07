# Strict comparison theorem for operator Riccati equations

Let `E` be a finite-dimensional
real inner product space, `a, b` real numbers, and `H, H₂, S, S₂ : ℝ → (E →L[ℝ] E)`. Suppose, as in
`ContinuousLinearMap.riccati_comparison`, that on `(a, b]` the operators `H t` and `H₂ t` are
self-adjoint and satisfy `H' = -H² - S` and `H₂' = -H₂² - S₂` (derivatives within `(a, b]`), that
`S` and `S₂` are continuous on `[a, b]` with `S t ≤ S₂ t` for `t ∈ (a, b]`, and that `H₂ t - H t`
tends to an operator `L ≤ 0` as `t` tends to `a` from the right. If `t₁ ∈ (a, b]` and
`S₂ t₁ - S t₁` is positive definite (`0 < ⟪(S₂ t₁ - S t₁) x, x⟫` for every `x ≠ 0`), then
`⟪H₂ t₁ x, x⟫ < ⟪H t₁ x, x⟫` for every `x ≠ 0`.
