# Radial Laplacian

`∂_ρ² Y(ρ, τ) + (2 / ρ) ∂_ρ Y(ρ, τ)`, with the radial derivative taken
within `[0, 1]` (the source's `ρ⁻² ∂_ρ(ρ² ∂_ρ Y)`). At `ρ = 0` the second term is `0` (Lean's
`2 / 0 = 0`).

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 3, equations (31) and (57).
