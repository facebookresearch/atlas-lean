# Exact Laplace-transform equation of the Gaussian SLFV pair

Let `κ` be the transition
laws of the lineage pair with exactly Gaussian parental jumps (`gaussianParentLaw θ`, `θ ≠ 0`)
started from `x₀, y₀`, and `𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]` with `Z = D / (4θ²)`. For `s ≥ 0`
and `t > 0`, `t ↦ 𝓜_t(s)` is differentiable at `t` with
`∂_t 𝓜_t(s) = 2Δλ (𝓜_t(s/(1+s))/(1+s) - 𝓜_t(s) - 2u₀ 𝓜_t(1+s/(3s+4))/(3s+4)) + (Δλu₀/2) 𝓜_t(1+s)`
and `Δ = 2π θ² u₀`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 4, Eqs. (36)–(37), with `u₀` kept general.
