# Kinetic crowd model with disease states

The data of the balance equation for `Nθ` walking
directions and the disease states `Λ`. A density field `ρ : ℝ → (Fin 2 → ℝ) → ℝ` is an argument of
the speed `v[ρ]` and of the interaction kernel `𝓑[ρ]`, so both may depend on the whole field, for
instance on the density derivatives that steer walkers towards less congested areas. The rates `μ`
and `η` are evaluated at the local density `ρ(t, x)`. The turning probabilities `A_h(i)` depend on
the position only, through the geometry of the domain.

## Sources

- J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23, doi:10.1007/s11538-023-01127-6, Section 2.2, Eqs. (1) and (3).
