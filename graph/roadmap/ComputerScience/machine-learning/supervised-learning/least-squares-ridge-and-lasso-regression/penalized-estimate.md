# Penalized least-squares estimate

For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ` and a real number `β`, the vector
$(M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$, with Mathlib's inverse, which is $0$ for a
singular matrix.

## Sources

- introduced here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is defined there as the minimizer of the objective, for a positive definite `Λ`.
