# Estimates in weight space and in function space

Let `Φ : Matrix σ ι ℝ` be a real matrix
that maps `ι → ℝ` onto `σ → ℝ`, with null space `G`; let `Θ` be a complement of `G`, `Δ` a positive
definite matrix on `σ` and `B` a real matrix with `ι` columns and null space `Θ`. Then for all
indices `X : ν → σ`, data `y : ν → ℝ` and $\beta > 0$, `Φ` maps the penalized estimate for the rows
of `Φ` at `X`, with penalty $\Phi^{\mathsf T} \Delta \Phi + B^{\mathsf T} B$, to the penalized
estimate for the rows of the identity matrix at `X`, with penalty `Δ`.

## Sources

- S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 5 (Sect. 3.2), with Claim 2 (Sect. A.1), which are stated there for the design matrix of sequence space and training sequences.
