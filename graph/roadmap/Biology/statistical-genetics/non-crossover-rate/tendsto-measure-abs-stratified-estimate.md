# The stratified estimate is consistent

For a probability law `μ` stratified into bins `S`,
a measurable event `E`, and counts `m t b` with `m t b → ∞` as `t → ∞` for every bin `b`, let the
draws follow `S.sampleLaw (m t)`. For every `ε > 0`, the probability that the stratified estimate
differs from `ncoRate μ E` by at least `ε` tends to `0`.

## Sources

- derived here, for the estimate of A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes"): by Chebyshev's inequality, with the variance `∑_b S.weight b² σ_b² / m t b` of the stratified estimate, where `σ_b²` is the variance of the indicator of `E` conditioned on bin `b`.
