# Maternal age implied by an observed ratio at a fixed age ratio

For mutation types `1`
and `2` with parental-age effects `e₁` and `e₂`, an observed ratio `R` of their counts and a
ratio `γ` of paternal to maternal age, the maternal age
`(R * (αp² + αm²) - (αp¹ + αm¹)) / (γ * (βp¹ - R * βp²) + (βm¹ - R * βm²))`, where
`βp¹ = e₁.paternalSlope`, `αp¹ = e₁.paternalIntercept`, `βm¹ = e₁.maternalSlope`,
`αm¹ = e₁.maternalIntercept`, and likewise for `e₂`. When the denominator is nonzero, this
maternal age `Gm`, with the paternal age `Gp = γ * Gm`, is the only solution on the line
`Gp = γ * Gm` of the linear equation to which `expectedRatio e₁ e₂ Gp Gm = R` reduces where
`expectedCount e₂ Gp Gm` is positive (`generationTime_of_mutationTypeRatios`). When the
denominator is `0` the value is `0` (Lean's `x / 0 = 0`).
