# Hazard form for the first point of a Cox process with the Gaussian SLFV intensity

For the first point `T₀` of a Cox process with intensity `ρ*(δ)` along an arbitrary random
squared-distance path `δ`, standardized distance `Z_u = δ(u) / (4θ²)` and
`𝓜_u(s) = E[e^{-s Z_u} 𝟙{T₀ > u}]`, for `t ≥ 0`
`Pr(T₀ > t) = exp(-π θ² u₀² λ ∫_0^t 𝓜_u(1) / 𝓜_u(0) du)`,
where `𝓜_u(1) / 𝓜_u(0) = E[e^{-Z_u} | T₀ > u]`: the conditional coalescence hazard at time `u`
is `π θ² u₀² λ 𝓜_u(1) / 𝓜_u(0)`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.1, Eqs. (20)–(21); Section 4, Eqs. (30) and (35).
