# Likelihood (Eq. (4))

For a mutation tree `T`, fitnesses `F`, `ε, θ, ν : ℝ`, a list `L`
of events, event times `t`, a sampling time `τ`, rates `Θ : Fin n → ℝ`, spacings
`d : Fin n → ℕ` and counts `a`: the product of `timeLikelihood Θ d`, `rateLikelihood θ ν Θ`,
`mutationLikelihood T F ε t L (Pi.single 0 1, 0)` and the multinomial mass
`multinomialReal (∑ k, a k) (sampledState T F ε t τ L (Pi.single 0 1, 0)) a`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4).
