# Posterior odds iff

Let `L_f` and `L_baseline` be the positive likelihoods at the two fractions. For prior
probability `0 < prior < 1` and odds threshold `0 < δ`, the posterior odds
`(L_f / L_baseline) * (prior / (1-prior))` are at least `δ` if and only if the tumor score is
finite and at least `log₁₀ δ - log₁₀ (prior / (1-prior))`. Equality suffices.
