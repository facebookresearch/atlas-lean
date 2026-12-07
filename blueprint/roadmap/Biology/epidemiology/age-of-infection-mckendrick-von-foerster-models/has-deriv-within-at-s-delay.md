# Delayed return fluxes

For a solution with continuously differentiable densities and
continuous residual susceptibilities, at a time `t ∈ [0, Tend]` after every window end
(`0 ≤ T_R < t` and `0 ≤ T_j < t`), the susceptible equation reads
`S' = -ρ_S I S + θ I(t - T_R) e^{-∫₀^{T_R} ρ_R(s) I(t - T_R + s) ds}`
`+ ∑_j p_j(t - T_j) e^{-∫₀^{T_j} ρ_j(s) I(t - T_j + s) ds} - ∑_j p_j(t)`.

## Sources

- R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1, doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, eq. (3.4) and Lemma A.1.
