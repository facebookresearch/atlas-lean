# The estimate in function space with an inverse kernel

For a positive definite matrix
`K : Matrix σ σ ℝ`, indices `X : ν → σ`, data `y : ν → ℝ` and $\beta > 0$, the penalized estimate
for the rows of the identity matrix at `X`, with penalty $K^{-1}$, is
$K_{*X} (K_{XX} + \beta I)^{-1} y$, where $K_{*X}$ is the matrix of the columns of `K` at `X` and
$K_{XX}$ that of its rows and columns at `X`.

## Sources

- S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Definition 4 with Eq. (3), and Lemma 3 (Sects. 2.3 and 3.2), which state it for $\beta = \sigma_n^2$, the noise variance of Gaussian-process regression: the mean of the posterior (3) is the maximum a posteriori estimate, and Lemma 3, for the identity matrix as design, makes that estimate the minimizer of the penalized objective with penalty $K^{-1}$.
