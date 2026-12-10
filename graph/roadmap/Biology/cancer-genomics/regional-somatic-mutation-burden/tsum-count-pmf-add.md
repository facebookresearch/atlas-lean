# Upper-tail `p`-value

For `μ, σsq > 0`, `C ≥ 0` and `p ≥ 0` on `I`, the uncorrected
`p`-value of an observed count `m`, the upper tail `P(N ≥ m) = ∑_{k ≥ 0} P(N = k + m)` of the
count's law, is `1 - ∑_{k < m} NB(k)` with `NB` the negative binomial mass function of
`countPMF_eq_negBinomialPMF` (no mid-`p` correction).
