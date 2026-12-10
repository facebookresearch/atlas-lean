# Eager lower virtual-revenue inequality, quantile form

Let every reserve be
nonnegative, let the values be independent with probability laws `ν j`, let bidder `i`'s law give
no mass to negative values and be `IsRegular`, let `quantilePrice (ν i) 1 ≤ r i`, and let bidder
`i`'s payment be integrable under `Measure.pi ν`. With `Rᵢ = revenueCurve (ν i)`,

`limitAtZero Rᵢ + ∫_{(0,1]} rightSlope Rᵢ(q) · Qᵢ(quantilePrice (ν i) q) dq ≤ E[payᵢ]`,

where `Qᵢ` is bidder `i`'s interim allocation in this eager auction. The per-bidder upper bound
for an incentive-compatible mechanism has the same form with that mechanism's own interim
allocation, which need not be `Qᵢ`.
