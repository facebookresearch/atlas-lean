# Exact Laplace-transform equation of the Gaussian SLFV pair, integrated form

Let `κ` be
the transition laws of the lineage pair with exactly Gaussian parental jumps
(`gaussianParentLaw θ`, `θ ≠ 0`) started from `x₀, y₀`, and `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]`
with `Z = D / (4θ²)`. For `s ≥ 0` and `t ≥ 0`,
`𝓜_t(s) = e^{-s ‖x₀ - y₀‖² / (4θ²)} + ∫_0^t laplaceRHS(𝓜_u)(s) du`, where
`laplaceRHS(M)(s) = 2Δλ (M(s/(1+s))/(1+s) - M(s) - 2u₀ M(1+s/(3s+4))/(3s+4)) + (Δλu₀/2) M(1+s)`
and `Δ = 2π θ² u₀`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 4, Eqs. (30) and (36)–(37), with `u₀` kept general.
