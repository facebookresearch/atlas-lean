# Maximum likelihood estimates are Poisson regression estimates

If every cell has a site,
`θ` maximizes the log-likelihood over all parameters if and only if `coef θ` maximizes the
Poisson regression log-likelihood with design `design` and offsets `offset L` over all
coefficient vectors.

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Poisson framework".
