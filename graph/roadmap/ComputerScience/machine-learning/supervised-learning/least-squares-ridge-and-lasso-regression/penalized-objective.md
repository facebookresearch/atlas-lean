# Penalized least-squares objective

For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ`, a real number `β` and a vector `w : ι → ℝ`, the value
$\|y - M w\|^2 + \beta\, w^{\mathsf T} \Lambda w$, where $\|\cdot\|$ is the Euclidean norm.

## Sources

- introduced here, for the objective of Definition 3 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is stated there for the rows of the sequence design matrix at the training sequences and a positive definite `Λ`.
