# Model

The laws of the random ingredients of the model of Foutel-Rodier, Charpentier and Guérin.
`infLaw` is the law of an infection history `θ`, which carries an infectiousness curve
`inf θ : ℝ → ℝ` (`λ`) and an infectious period `infPeriod θ` (`T_I`). `suscLaw` is the law of a
susceptibility history `ω`, which carries a susceptibility curve `susc ω : ℝ → ℝ` (`σ`), a
function of the time since the last immunizing event. `vacLaw` is the law of the time `T_V`
between two vaccine doses.

## Sources

- F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z; preprint arXiv:2306.13633v3, Section 2.1.
