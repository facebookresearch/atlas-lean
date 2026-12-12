# Mean infected count at the lower end of the mean gain window

Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀`, `I₀` be initial counts.
Then, for the gain `K = (δ̄ - d̄) / v̄`, the infected count of
`randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] = I₀` for every `k`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Theorem 5.2 (iii). https://doi.org/10.48550/arXiv.2011.00790
