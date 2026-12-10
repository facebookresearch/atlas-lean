# Sampling Likelihood

The likelihood of the expression vector y given the effects b = (a, d) of one SNP: the product
over individuals i of the normal density with mean `expressionMean μ g b i` and variance 1 / τ at
`y i`, the residuals being independent N(0, 1 / τ) (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). At τ = 0 every factor is 0 (Lean's `0⁻¹ = 0` and Mathlib's zero-variance
density).
