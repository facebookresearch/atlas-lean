# The radial potential of a closed `1`-form, integral form

Let `s` be an open set,
star-convex about `c`, and let `ω : E → E →L[𝕜] F` (with `F` complete) be differentiable on `s`
with symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then at every
`b ∈ s` the map `z ↦ ∫ t in 0..1, ω (AffineMap.lineMap c z t) (z - c)` has derivative `ω b`.
