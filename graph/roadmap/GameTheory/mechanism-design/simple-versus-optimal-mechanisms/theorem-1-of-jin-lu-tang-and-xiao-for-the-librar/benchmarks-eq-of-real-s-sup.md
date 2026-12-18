# The benchmarks as real suprema, and their ratio

For probability laws `μ i` on `[0, ∞)`
with `IsRegular (μ i)`, write `A = sSup {anonymousRevenue μ p | p ≥ 0}` and
`S = sSup {sequentialPostedPriceRevenue μ σ p | σ, p ≥ 0}`. Then
`anonymousPricingBenchmark μ = ENNReal.ofReal A`,
`sequentialPostedPriceBenchmark μ = ENNReal.ofReal S` and `(SPM / AP).toReal = S / A`. For `A > 0`
this is the usual ratio. For `A = 0` the extended quotient is `0 / 0 = 0` in `ℝ≥0∞`, and the real
quotient is `S / 0 = 0`. The suprema need not be attained.
