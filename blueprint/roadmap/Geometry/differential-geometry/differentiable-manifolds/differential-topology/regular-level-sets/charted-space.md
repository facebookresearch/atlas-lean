# Charted Space

Let `𝕜` be `ℝ` or `ℂ`, `E` a finite-dimensional and `F` a complete normed space over
`𝕜`, `f : E → F` a map that is `Cⁿ` (`1 ≤ n`) on an open set `U ⊇ f ⁻¹' {y}` with `fderiv 𝕜 f x`
surjective at every point `x` of `f ⁻¹' {y}`, and `H` a finite-dimensional normed space with
`dim H + dim F = dim E`. This is the charted-space structure on the level set `f ⁻¹' {y}`,
modelled on `H`, whose chart at a point `a` is `x ↦ e (π (x - a))`, where `π` is a continuous
projection of `E` onto `ker (fderiv 𝕜 f a)` and `e : ker (fderiv 𝕜 f a) ≃ H` a linear
isomorphism. Its domain is a neighbourhood of `a` in the level set on which
`x ↦ (f x, π (x - a))` is a homeomorphism onto its image with invertible derivative.
