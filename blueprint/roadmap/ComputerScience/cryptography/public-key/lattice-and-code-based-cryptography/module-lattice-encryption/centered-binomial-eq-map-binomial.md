# The centered binomial law as a translated binomial

For positive `η`, the law
`centeredBinomial η` is obtained by taking Mathlib's binomial measure with `2η` trials and success
probability `1/2`, converting it to a PMF on `ℕ`, and sending each count `k` to `k - η` in `ℤ`.
