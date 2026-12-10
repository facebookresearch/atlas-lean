# Closed form for buyers already in nonincreasing order, in `ℝ≥0∞`

Let `μ₀` be a shifted
equal-revenue law of scale `c` and each `ν i` a finite-parameter triangular or point-mass law with
top value `v i` and top-atom probability `q i`, with `v` nonincreasing. Then every
`IsBayesianAdmissible` mechanism under `Fin.cons μ₀ ν` satisfies
`ENNReal.ofReal R ≤ ENNReal.ofReal B`, where `R` is its expected total payment and
`B = c + ∑ i, v i * q i * ∏ j < i, (1 - q j)`.
