# Survival Laplace

The Laplace transform at `φ` of a measure `ν` on `ℝ^d` conditioned on a positive total mass
`∑ᵢ xᵢ > 0`: the integral of `e^{-φ·x}` against `ν[|{x | 0 < ∑ᵢ xᵢ}]`, the restriction of `ν` to
`{x | 0 < ∑ᵢ xᵢ}` divided by its mass (`ProbabilityTheory.cond`). When that set has `ν`-measure `0`
or `∞`, the conditioned measure is `0` (`ProbabilityTheory.cond_eq_zero`), and so is this value
(`MeasureTheory.integral_zero_measure`). The definition accepts any measure `ν` and vector `φ`.
