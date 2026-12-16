# State Posterior

The posterior weight of the eQTN state s given y,
`stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s / geneLikelihood τ μ p0 Λ δ g A y`, for the null
state as well; it is 0 when the denominator is 0 (Lean's `x / 0 = 0`). For `s = some j` it is the
posterior probability that SNP j is the eQTN (Veyrieras et al. 2008, Methods, "Posterior
Probabilities", Eq. (12)).
