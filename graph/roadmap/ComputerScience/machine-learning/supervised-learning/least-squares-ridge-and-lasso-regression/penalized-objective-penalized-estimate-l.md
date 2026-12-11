# The penalized estimate is the unique minimizer

For a real matrix `M : Matrix ν ι ℝ`, a
vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and $\beta > 0$, the penalized
estimate $w^* = (M^{\mathsf T} M + \beta \Lambda)^{-1} M^{\mathsf T} y$ gives the objective
$\|y - M w\|^2 + \beta\, w^{\mathsf T} \Lambda w$ a strictly smaller value than every other vector
`w`: it is the unique minimizer of the objective.

## Sources

- derived here, for the estimate $w_{\mathrm{OPT}}(\Lambda, \beta)$ of Definition 3 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.2; its Eq. (4) and Lemma 3 (Sect. 3.2) give this closed form for $\Lambda = W^{-1}$ and $\beta = \sigma_n^2$.
