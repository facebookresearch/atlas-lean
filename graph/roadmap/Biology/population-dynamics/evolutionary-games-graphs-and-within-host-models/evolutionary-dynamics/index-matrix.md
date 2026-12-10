# Information index matrix of the multi-trait Darwinian population model

The `n × n`
matrix `I(Θ) = diag(w₁⁻², …, wₙ⁻²) + Γ_U(Θ) κ κᵀ`, with entries `δᵢⱼ / wᵢ² + Γ_U(Θ) κᵢ κⱼ`,
where `Γ_U` is `birthCompetitionRatio`, for arbitrary real parameters, with `1 / 0` read as `0`.

Kwessi's version, Theorem 3.6: under (H1), (H2) and (H3), the last saying that the density of
`x_t` at `t = 1` is `G(x, Θ, U) = b(Θ) exp(-c_U(Θ) x)`, the matrix with diagonal entries
`1/wᵢ² + κᵢ² Γ_U(Θ)` and off-diagonal entries `κᵢ κⱼ Γ_U(Θ)`, which the source calls the
Fisher information matrix of the system (3.7).

## Sources

- E. Kwessi, "Information theory in a Darwinian evolution population dynamics model", arXiv:2403.05044 (2024), Theorem 3.6.
