# Refined ritz projection bound

The refined Ritz bound (3.4) in orthogonal-projection form. Write `T` for
`quadraticCompanionA D K - μ • quadraticCompanionB M`. Then
`‖z - (ℂ ∙ x).starProjection z‖ ≤ Real.sqrt (1 + ‖lam‖ ^ 2) *
(‖lam - μ‖ * (‖quadraticCompanionB M‖ + ‖T‖) + ‖T‖ * ‖x - S.starProjection x‖) /
(‖S.starProjection x‖ * ‖R.symm.toContinuousLinearMap‖⁻¹)`,
where `‖S.starProjection x‖ > 0` is assumed, and
`‖R.symm.toContinuousLinearMap‖⁻¹ > 0` because the lower block `R` is invertible. The
normalized companion eigenvector determines the first
block of the supplied decomposition. If `z` has residual no larger than any unit vector in
the trial subspace `S`, this bound controls its distance from the eigenvector line. For a
unit `z` this distance is the sine of the angle with the line.
