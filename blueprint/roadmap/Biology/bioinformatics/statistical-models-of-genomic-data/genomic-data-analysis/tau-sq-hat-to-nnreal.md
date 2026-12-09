# `τ̂²` as a prior variance

With a positive floor `c₀`, `(tauSqHat iqr S̄² c₀).toNNReal` is
nonzero and its value in `ℝ` is `tauSqHat iqr S̄² c₀`: it is a valid `τ2 : ℝ≥0` with `τ2 ≠ 0`
for `logNormalMeasure`, `logNormalPDFReal` and `IsDispersionShrinkageEstimate`.
