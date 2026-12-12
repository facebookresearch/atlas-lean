# Eager lower virtual-revenue inequality

**Eager lower virtual-revenue inequality** for one bidder. Let every reserve be
nonnegative, let the values be independent with probability laws `ν j` (profile law
`Measure.pi ν`), let bidder `i`'s law give no mass to negative values and be `IsRegular`, let
`quantilePrice (ν i) 1 ≤ r i`, and let bidder `i`'s payment be integrable under `Measure.pi ν`.
With `Rᵢ = revenueCurve (ν i)`,

`limitAtZero Rᵢ + E_b [∫_0^{winProb ν r b i} rightSlope Rᵢ] ≤ E[payᵢ]`,

the lower bound against fixed rivals averaged over profiles `b` drawn from `Measure.pi ν`.
