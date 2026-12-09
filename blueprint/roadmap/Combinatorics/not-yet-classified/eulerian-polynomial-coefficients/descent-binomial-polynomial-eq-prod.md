# Descent Binomial Polynomial eq prod

For `n,d : ℕ`, the rational polynomial satisfies `descentBinomialPolynomial n d = C((n!:ℚ)⁻¹)
* ∏ j ∈ Finset.range n, (X + C((j:ℚ)-(d:ℚ)))`. The subtraction in each factor is in `ℚ`; the
product is `1` for `n=0`.
