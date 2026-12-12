# Energy balance and its dissipative consequence

On an open time set and a bounded
open spatial domain, smooth solutions with nonnegative phase fractions summing to one satisfy

`E' = ∫ x in Ω, -tensorDissipation + sourcePower - volumeChangePower
  + spatialDiv tensorEnergyFlux`.

Here `freeEnergy` is the Ginzburg–Landau energy `∫ Ω, A Ψ(φ) + B a(φ, ∇φ) + N(φ, σ)`.
`Model` supplies positive `K`, `A`, `B` and globally smooth potentials; its matrix mobilities
are unused. `TensorMobilities` supplies globally smooth fourth-order mobilities, and
`IsTensorSmoothSolution` supplies globally smooth fields, the simplex constraint and all five
equations, using these tensor fluxes. No symmetry or isotropy is imposed. Both source pairings
in `sourcePower`, `S · N_σ` and `U · Pμ`, have positive signs, as in the proof's equations
(2.36) and (2.39), correcting the printed sign in Theorem 2.1. The boundary contribution is
the integral of the divergence of `tensorEnergyFlux`.

If the time set is convex, the sources vanish along the solution and this boundary contribution
is zero at every time, the energy is antitone provided the full mobility quadratic contractions
are nonnegative. Phase positivity is required only on matrices whose every column is tangent
to the Gibbs simplex; species positivity is required on all species-gradient matrices.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg and E. Sitka, "A multiphase Cahn–Hilliard–Darcy model for tumour growth with necrosis", arXiv:1701.06656v1 (2017), Theorem 2.1, its proof and Remark 2.1, https://doi.org/10.48550/arXiv.1701.06656.
