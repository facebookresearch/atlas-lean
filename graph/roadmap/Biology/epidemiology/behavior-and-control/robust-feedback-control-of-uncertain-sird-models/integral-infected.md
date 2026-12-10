# Mean of the infected count under linear feedback

Let `P` be a probability measure on
`Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, and let `K`, `S₀`,
`I₀` be real numbers. Then, writing `δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, the
infected count of `randomTrajectory δ v d K S₀ I₀` has mean
`𝔼[I(k)] = I₀ * multiplier δ̄ v̄ d̄ K ^ k = I₀ * (1 + δ̄ - v̄ * K - d̄) ^ k` for every `k`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Lemma 5.1 and Eq. (12). https://doi.org/10.48550/arXiv.2011.00790
