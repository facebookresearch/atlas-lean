# Orthogonalizing matrices keep the estimate in the complement

For a real matrix
`Φ : Matrix σ ι ℝ` with null space `G`, a complement `Θ` of `G` in `ι → ℝ` and a matrix
`Λ : Matrix ι ι ℝ` that orthogonalizes `Θ` and `G`, for all indices `X : ν → σ`, data `y : ν → ℝ`
and $\beta > 0$ the penalized estimate for the rows of `Φ` at `X`, with penalty `Λ`, lies in `Θ`.

## Sources

- S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 1 (Sect. 3.1), which is stated there for the design matrix of sequence space and training sequences.
