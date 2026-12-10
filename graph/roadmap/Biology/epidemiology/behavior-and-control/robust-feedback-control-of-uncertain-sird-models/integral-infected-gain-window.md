# Control of the mean infected count in the mean gain window

Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀` and `I₀ > 0` be initial
counts and `K` a gain with `(δ̄ - d̄) / v̄ < K < (1 - B.dmax) / B.vmax`. Then the infected count
of `randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] / I₀ → 0` as `k → ∞` and
`𝔼[I(k)] ≤ I₀` for every `k`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Theorem 5.2 (i), (ii) with condition (11). https://doi.org/10.48550/arXiv.2011.00790
