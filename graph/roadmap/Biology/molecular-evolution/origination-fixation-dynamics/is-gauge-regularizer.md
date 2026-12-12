# Gauge regularizers

For a finite alphabet `A`, a length `ℓ`, a real subspace `Θ` of the
weight vectors on subsequence features and a matrix `Λ` on subsequence features, `Λ` is positive
definite and, for every number `t` of measurements, all training sequences
`X : Fin t → (Fin ℓ → A)`, measurements `y : Fin t → ℝ` and $\beta > 0$, the penalized estimate
$(\Phi_X^{\mathsf T} \Phi_X + \beta \Lambda)^{-1} \Phi_X^{\mathsf T} y$ lies in `Θ`, where $\Phi_X$
is the matrix of the rows of the design matrix at `X`.

## Sources

- introduced here, for the `Θ`-regularizers of Definition 3 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is stated there for a set of training sequences and with the estimate defined as the minimizer of the objective.
