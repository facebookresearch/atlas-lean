# Probability of a presence/absence matrix

For parameters `θ`, a number `F` of families
and a matrix `X : Fin F → G → Bool`, `θ.matrixLaw F` gives `{X}` the probability
`∏ i, ∑ k, joint θ (X i) k`, the product over the rows of their mixture probabilities.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Selection of the optimal number of partitions (K)" (log-likelihood display).
