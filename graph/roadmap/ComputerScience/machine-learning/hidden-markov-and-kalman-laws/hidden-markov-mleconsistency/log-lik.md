# Log-likelihood

`𝓛_n(θ) = log p̄_θ(Y_0, …, Y_n)` of the first `n + 1` observations, the
logarithm of `likelihood (M.toHMM θ) ω n`. `Real.log` sends `0` to `0` (not `-∞`) and `x < 0` to
`log |x|`; on `Θ` under `HMMFamily.Regular` the likelihood is positive.
