# The `k = 0` term of the one-tailed confidence probability

For every rate `rate`,
standard deviation `s` and variant size `δ`, `confidenceProbOneTailed rate s δ` equals
`e^{-rate} / 2` plus the sum over `k ≥ 1` of `e^{-rate} rateᵏ / k!` times
`samplingProbOneTailed s δ k`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and Methods, Numerical Methods (the `N + 1` terms of Eq. (8), from `k = 0`).
