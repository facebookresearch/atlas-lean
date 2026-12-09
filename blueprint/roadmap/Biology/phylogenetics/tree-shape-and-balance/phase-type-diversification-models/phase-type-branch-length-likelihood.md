# Branch-length likelihood under phase-type waiting times to speciation

For `IsValidPH α Q`, the waiting-time law `phaseTypeMeasure` is a probability
measure with distribution function `phaseTypeCDF` and survival function
`phaseTypeSurvival` at nonnegative times, density `phaseTypeDensity` (as the derivative of
the distribution function at positive times) and mean `phaseTypeMean`.
For a tree `T` with positive branches, internal lengths `b₁, …, bₖ` and pendant
lengths `b̃₁, …, b̃ℓ` with `k = ℓ - 1`, the likelihood is
`∏ᵢ α e^{Qbᵢ} q × ∏ⱼ α e^{Qb̃ⱼ} 1`, identified with the measure-based likelihood
(densities and censored tail probabilities); with tip permutations counted it
is multiplied by `(ℓ - 1)!`. Independent trees multiply, and independent
pendant waiting times jointly survive with the product of survivals at nonnegative
lengths. Every
Coxian representation with positive rates is a valid phase-type representation,
and with one exponential phase (`Q = -λ`) the likelihood is the Yule
branch-length likelihood `∏ᵢ λ e^{-λbᵢ} ∏ⱼ e^{-λb̃ⱼ}`.

## Sources

- A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of phylogenies under phase-type distributed times to speciation and extinction", Bulletin of Mathematical Biology 84(10) (2022) 118, https://doi.org/10.1007/s11538-022-01072-w, PMCID PMC9474389, Definitions 1-2, Theorem 1, Section 2.4, Eqs. (14)-(17).
