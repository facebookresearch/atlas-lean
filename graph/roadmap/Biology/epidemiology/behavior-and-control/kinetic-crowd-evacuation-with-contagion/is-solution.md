# Classical solution of the kinetic crowd model

`f` solves the balance equation
`∂ₜ fᵢⱼ + div_x (vᵢ[ρ] fᵢⱼ) = J_{ij}[f]` of Eq. (3), with `ρ` the density of `f`, at every time
`t ∈ (0, T)` and position `x ∈ Ω`, for every direction and disease state. The time slices and the
transport fluxes are differentiable there, so the derivatives in the equation are the classical
ones. Boundary conditions at walls and exits are not part of this predicate.

## Sources

- J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23, doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3).
