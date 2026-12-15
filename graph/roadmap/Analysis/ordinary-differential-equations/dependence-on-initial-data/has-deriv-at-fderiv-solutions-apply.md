# The derivative solves the variational equation

Under the hypotheses of
`ODE.hasFDerivAt_solutions_initial`, for `t ∈ J`, `x ∈ U₀` and `v : E`, the curve
`s ↦ D_x θ (s, x) v` has derivative `DV (θ (t, x)) (D_x θ (t, x) v)` at `t`, where
`D_x θ (s, x) = fderiv ℝ (fun y ↦ θ (s, y)) x`.
