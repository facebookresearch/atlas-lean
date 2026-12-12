# Minimizers of the objective are the penalized estimate

For a real matrix
`M : Matrix ν ι ℝ`, a vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and
$\beta > 0$, a vector `w` at which the objective $\|y - M v\|^2 + \beta\, v^{\mathsf T} \Lambda v$
is at most its value at every vector `v` is the penalized estimate
$(M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$.

## Sources

- derived here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2.
