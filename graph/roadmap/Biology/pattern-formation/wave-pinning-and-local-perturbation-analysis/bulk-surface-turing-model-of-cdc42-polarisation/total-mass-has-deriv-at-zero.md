# Mass conservation in the bulk-surface Cdc42 model

Mass conservation for the
bulk-surface Cdc42 model on the ball `Ω = {‖x‖ < R}` with membrane `Γ = {‖x‖ = R}`,
for arbitrary reaction terms `F(A,I)` and `Q(A,I,G)`.
The cytosolic species satisfies `∂t G = DG Δ G` and the outward-flux condition
`-DG ∇G · n = Q`; the membrane species satisfy `∂t A = F + DA ΔΓ A` and
`∂t I = -F + Q + DI ΔΓ I`. All three diffusion coefficients and the radius are
positive. The total bulk plus membrane mass has derivative zero at every time in
an open time set `T`.

This is the classical-solution formulation: `G`, `A`, and `I` are represented by
jointly `C²` ambient extensions on `T × ℝ³`, with only their bulk or membrane
restrictions entering the model. This sufficient regularity makes the mass integrals
finite and permits differentiation under them on the compact spatial closures.
No particular kinetics or unproved prerequisite is assumed. In particular, the
source's `F = k₂ I - k₋₂ A + k₃ A² I` and
`Q = k₁ G (kmax - (A + I)) - k₋₁ I` are instances.

## Sources

- J. Borgqvist, A. Malik, C. Lundholm, A. Logg, P. Gerlee, and M. Cvijovic, "Cell polarisation in a bulk-surface model can be driven by both classic and non-classic Turing instability", npj Systems Biology and Applications 7, 13 (2021), Results, "The reaction–diffusion model of Cdc42 activation", equations (1)–(3) and the mass-conservation computation after (3); https://doi.org/10.1038/s41540-021-00173-x.
