# Likelihood of the off-diagonal Hi-C counts

For counts `u p` on the pairs `p = (i, j)`
with `i < j`, the product `∏_{i<j} e^{-θ i j} θ i j ^ u i j / u i j!` of the Poisson
probabilities, written with `poissonLik`.

## Sources

- M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893, Methods, "The BACH algorithm", the joint likelihood display.
