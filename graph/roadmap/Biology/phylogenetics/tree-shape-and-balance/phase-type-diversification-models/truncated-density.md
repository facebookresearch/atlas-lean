# Truncated Density

Depth-`n` first-event density, by cases. `truncatedDensity b d 0 t T = 0`. On a leaf,
`truncatedDensity b d (n+1) t .nil = noEvent b d t + ∫ s in [0, t],
2 * b * noEvent b d s * extinctionProb b d (t - s) *
truncatedDensity b d n (t - s) .nil`. On `.node x l r`,
`truncatedDensity b d (n+1) t (.node x l r)` equals
`b * noEvent b d (t - x) * truncatedDensity b d n x l * truncatedDensity b d n x r +
∫ s in [0, t - x], 2 * b * noEvent b d s * extinctionProb b d (t - s) *
truncatedDensity b d n (t - s) (.node x l r)`, with both daughters' densities at depth `n`.
Density is with respect to Lebesgue measure on visible bifurcation ages for a fixed
planar topology.
