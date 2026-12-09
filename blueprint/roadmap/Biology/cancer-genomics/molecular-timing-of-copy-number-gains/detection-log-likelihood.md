# Detection Log Likelihood

The **detection-conditioned binomial log-likelihood** of `M` clonal mutations with `mᵢ`
mutant reads out of `dᵢ` and read success probabilities `pᵢ j` in allele state `j`:
`∑ᵢ log ((∑_j Binom(mᵢ; dᵢ, pᵢ_j) q_j) / (1 - ∑_j (1 - pᵢ_j)^{dᵢ} q_j))`. A zero denominator
gives the quotient `0`, and `Real.log` takes `log 0 = 0` and `log x = log (-x)` for `x < 0`; such
terms are no log-probabilities (`detectedPmf_pos` gives conditions under which every argument is
positive).
