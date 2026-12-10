# Detection-conditioned log-likelihood of allele-state read counts

`∑ᵢ log ((∑_{j=1}^{N_t - N_b} Pr(mᵢ | fᵢ = a_j) q_j) / (1 - ∑_j (1 - a_j)^{dᵢ} q_j))` with
binomial read counts of success probability `a_j = j / N_t`. A zero denominator gives the
quotient `0`, and `Real.log` takes `log 0 = 0` and `log x = log (-x)` for `x < 0`; such terms are
no log-probabilities.

## Sources

- Z. Wang et al., Nature Communications 15 (2024) 2025, Methods, Eq. (3), https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155).
