# The mean infected count decays exactly past the lower end

Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀` and `I₀ > 0` be initial
counts and `K < (1 - B.dmax) / B.vmax` a gain. Then the infected count of
`randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] / I₀ → 0` as `k → ∞` if and only if
`(δ̄ - d̄) / v̄ < K`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Theorem 5.2 (i) and its proof. https://doi.org/10.48550/arXiv.2011.00790
