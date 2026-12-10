# Joint prior for `n + 1` clusters

For `N` observed sequences, a Dirichlet concentration
`γ`, an inverse-gamma shape `a` and rate `b` and variance bounds `L` and `U`, `prior N n γ a b L U`
is the product of `weightPrior n γ`, `varPrior (n + 1) a b L U` and `centerPrior N (n + 1)` on the
parameters `(π, σ², c)`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
