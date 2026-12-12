# Genome Estimator

For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g : Fin m → ℝ`, the number
`(n ∑ᵢ g i - ∑ᵢ k i) / (n - ∑ᵢ k i)`, taken to be `0` when `n = ∑ᵢ k i`. With a common level
`k i = k` and `g i` the truncated form at locus `i`, it is Shi, Kichaev and Pasaniuc's estimate of
total SNP heritability, their Equation 12, which they obtain by summing the equations of their
Equation 10.
