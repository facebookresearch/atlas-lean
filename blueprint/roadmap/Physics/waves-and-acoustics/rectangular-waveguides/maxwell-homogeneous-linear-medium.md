# Maxwell Homogeneous Linear Medium

Maxwell's equations in a homogeneous isotropic linear medium: `C¹`
characterization through the macroscopic equations, plus the `C²`
divergence-propagation consequence.

Let `Ω ⊆ ℝ³` be open, `J ⊆ ℝ` an open interval, and `ε > 0`, `μ > 0`, `σ ≥ 0`
the permittivity, permeability and conductivity. For continuously differentiable
`E, H : Ω × J → ℝ³`, `solvesMaxwell` (the four equations `∇ ⬝ E = 0`,
`∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH`, `∇ ⨯ H = σ E + ε ∂ₜE`) holds if and only if the
macroscopic Maxwell equations with zero free charge and no impressed current hold
for the constitutive fields `D = ε E`, `B = μ H` and conduction current
`J = σ E`: `∇ ⬝ D = 0`, `∇ ⬝ B = 0`, `∇ ⨯ E = -∂ₜB`, `∇ ⨯ H = J + ∂ₜD`.

Moreover, for twice continuously differentiable fields satisfying the two curl
equations on `Ω × J`, taking the divergence gives `∂ₜ(∇ ⬝ H) = 0` and
`ε ∂ₜ(∇ ⬝ E) = -σ ∇ ⬝ E`, so the divergence equations hold for all times in the
interval `J` once they hold at one time.

## Sources

- D. H. Staelin, *Electromagnetics and Applications*, §2.5, "Maxwell's equations and media", https://phys.libretexts.org/Bookshelves/Electricity_and_Magnetism/Electromagnetics_and_Applications_%28Staelin%29/02%3A_Introduction_to_Electrodynamics/2.05%3A_Electric_and_magnetic_fields_in_media; J. D. Jackson, *Classical Electrodynamics*, 3rd edition, Wiley, 1999, Chapter 6; D. M. Pozar, *Microwave Engineering*, 4th edition, Wiley, 2012, Chapter 1.
