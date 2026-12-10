# Lebesgue density of the reweighted prior

For `τ² ≠ 0`, `unnormalizedPosterior` has
density `φ ↦ ENNReal.ofReal (nbLikelihood y ν φ * logNormalPDFReal m₀ τ² φ)` with respect to
Lebesgue measure.
