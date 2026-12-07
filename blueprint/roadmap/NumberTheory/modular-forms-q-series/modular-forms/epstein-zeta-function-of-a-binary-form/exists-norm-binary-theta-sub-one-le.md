# A uniform bound for `Θ_z - 1`

For every `y₀ > 0` there is `κ > 0` such that for all
`z = x + iy` with `|x| ≤ 1/2` and `y ≥ y₀`, and all `t ≥ 1`,
`|Θ_z(t) - 1| ≤ (1 + 2y/κ)² e^{-κ (t - 1)/y}`, where `Θ_z` is `binaryTheta z`.

## Sources

- the estimate behind the analytic continuation of the Epstein zeta function by the theta integral, C. L. Siegel, *Lectures on advanced analytic number theory*, Ch. 1, §5 (p. 41 ff.); made uniform in `z` with Mathlib's `EisensteinSeries.r_lower_bound_on_verticalStrip`.
