# Payment is at most virtual revenue (single agent, quantile space)

Let `μ` be a
probability law with `μ (Iio 0) = 0` whose curve `R = revenueCurve μ` is concave on `(0, 1]`, and
let `(Q, P)` be incentive compatible at every type and every report in `[0, ∞)`, with
`Q t ∈ [0, 1]` for `t ≥ 0`, nonnegative truthful utility at type `0`, and `P` integrable under
`μ`. Then `∫ P dμ ≤ r₀ · X₀ + ∫_{(0, 1]} R'(q) X(q) dq`, where `r₀ = limitAtZero R`,
`R' = rightSlope R`, `X = quantileAlloc μ Q` and `X₀ = topAlloc μ Q`. The endpoint term `r₀ X₀`
cannot be dropped in general.
