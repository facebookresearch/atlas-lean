# Statistic

The CPMA statistic `2 [n log (n / S) - n + S]` of the association p-values
`p_1, …, p_n ∈ (0, 1]` of one SNP across `n` phenotypes, where `S = -log p_1 - ⋯ - log p_n`, for
testing the rate `λ = 1`. With `n / 0 = 0` and `log 0 = 0` the formula gives `0` when `n = 0` and
`-2n` when `S = 0 < n`.

Cotsapas et al. (2011) define `CPMA = -2 ln(P[data | λ = 1] / P[data | λ = λ̂])` for the p-values
of one SNP across `n` phenotypes, where `-ln p` is exponential with rate `λ` and `λ̂` is the
maximum-likelihood rate.
