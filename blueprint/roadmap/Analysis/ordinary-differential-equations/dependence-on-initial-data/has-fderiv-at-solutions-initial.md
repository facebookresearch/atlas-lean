# Differentiability in the initial point

Let `V` be `C¹` on an open subset `U` of a
finite-dimensional real normed space `E`, let `J` be an open interval containing `t₀`, let `U₀ ⊆ E`
be open, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every `x ∈ U₀` the curve
`t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then for `t ∈ J` and
`x ∈ U₀`, the map `y ↦ θ (t, y)` has derivative `W (t, x)` at `x`, where
`W = linearSolutionOperator A t₀` is the solution operator of the variational equation
`w' = DV (θ (s, x)) w`, `w (t₀) = id`, with `A (s, y) = fderiv ℝ V (θ (s, y))`.
