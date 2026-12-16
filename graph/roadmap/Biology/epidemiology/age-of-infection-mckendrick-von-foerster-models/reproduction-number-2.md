# Reproduction index `𝓡₀(t)`

The source's index
`𝓡₀(t) = (ρ_S S + ∫₀^{T_R} ρ_R R + ∑_j ∫₀^{T_j} ρ_j V_j) / (θ + μ)`, computed from the
trajectory at time `t` without `I(t)`. With Lean's `x / 0 = 0` it is `0` when `θ + μ = 0`.

## Sources

- R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1, doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.5).
