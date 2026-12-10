# Components as product Bernoulli laws

For parameters `θ` over genomes `Fin N`, a pattern
`x` and a partition `k`, `joint θ x k = π_k * bernPMF p x`, where `bernPMF p x` is the product
over `j` of `p_j` if `x_j = 1` and `1 - p_j` if `x_j = 0`, with success probabilities
`p_j = 1 - ε_kj` if `μ_kj = 1` and `p_j = ε_kj` if `μ_kj = 0`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
