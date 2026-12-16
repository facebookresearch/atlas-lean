# The mixture density

Let `D` be a dissimilarity, `x : Fin N → X` observed sequences,
`θ = (π, σ², c)` a parameter for `k` clusters and `y` a sequence. Then the marginal of the
latent-variable model `joint D x` at `y` is the mixture density
`p(y | θ) = ∑ⱼ π j * f(y; x (c j), σ² j)` with `f = kernel D`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
