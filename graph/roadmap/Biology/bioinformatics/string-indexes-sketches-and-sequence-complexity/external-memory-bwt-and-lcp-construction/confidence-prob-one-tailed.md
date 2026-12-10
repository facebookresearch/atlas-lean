# One-tailed confidence probability

For a Poisson rate `rate`, a standard deviation `s`
and a variant size `δ`, `confidenceProbOneTailed rate s δ` is the sum over `k ≥ 0` of
`e^{-rate} rateᵏ / k!` times `samplingProbOneTailed s δ k`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and Corollary 5; the sum here is the full Poisson series over all `k ≥ 0`, as on the roadmap page, not truncated after the `N + 1` terms of Eq. (8) from `k = 0` (Methods, Numerical Methods).
