# Posterior mean of Gaussian-process regression on sequences

For a finite alphabet `A`, a
length `ℓ`, a kernel `K` on the sequences `Fin ℓ → A`, a noise variance $\sigma^2$, training
sequences `X : Fin t → (Fin ℓ → A)` and measurements `y : Fin t → ℝ`, the function on sequences
$K_{*X} (K_{XX} + \sigma^2 I)^{-1} y$, where $K_{*X}$ is the matrix of the columns of `K` at `X` and
$K_{XX}$ that of its rows and columns at `X`.

## Sources

- introduced here, for the maximum a posteriori estimate $f_{\mathrm{MAP}}(K, \sigma_n^2)$ of Definition 4 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.3, which is given there as the mean of the posterior law (3), for a positive definite `K`.
