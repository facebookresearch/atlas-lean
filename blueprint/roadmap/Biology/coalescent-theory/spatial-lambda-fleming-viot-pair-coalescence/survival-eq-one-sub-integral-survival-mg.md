# Survival probability of the Gaussian SLFV pair as an integrated hazard

Let `κ` be the
transition laws of the lineage pair started from positions `x₀, y₀` (generator `pairGenerator`,
any probability parental laws), with `λ ≥ 0` and `θ ≠ 0`. With `Z = D / (4θ²)` and
`𝓜_u(s) = E[e^{-s Z_u} 𝟙{T₀ > u}]`, for `t ≥ 0`
`Pr(T₀ > t) = 𝓜_t(0) = 1 - π θ² u₀² λ ∫_0^t 𝓜_u(1) du`, the integrated form of
`∂_t Pr(T₀ > t) = -π θ² u₀² λ 𝓜_t(1)` (the source's Eq. (38), stated there for `u₀ = 1`).

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 4, Eqs. (30) and (38).
