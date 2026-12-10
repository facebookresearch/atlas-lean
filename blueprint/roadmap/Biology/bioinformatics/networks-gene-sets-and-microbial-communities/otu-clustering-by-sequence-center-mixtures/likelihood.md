# Likelihood of the observed sequences

For a dissimilarity `D`, observed sequences
`x : Fin N → X` and a parameter `θ = (π, σ², c)` for `k` clusters, `likelihood D x θ` is the
product over `i` of the mixture densities `p(x i | θ) = ∑ⱼ π j * f(x i; x (c j), σ² j)`, the
marginals of `joint D x` at the observed sequences.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
