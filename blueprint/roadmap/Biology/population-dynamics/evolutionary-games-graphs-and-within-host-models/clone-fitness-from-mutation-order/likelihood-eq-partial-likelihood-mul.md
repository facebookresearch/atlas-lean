# Likelihood eq partial Likelihood mul

For a mutation tree `T`, fitnesses `F`, `ε, θ, ν : ℝ`, a list `L`, event times `t`, a
sampling time `τ`, rates `Θ`, spacings `d` and counts `a`, `likelihood T F t ε θ ν L τ Θ d a`
equals the product of `partialLikelihood T F t ε θ ν L τ Θ d a` and
`mutationLikelihood T F ε t L (Pi.single 0 1, 0)`.
