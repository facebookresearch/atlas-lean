# Grindrod Fitness Gradient Dispersal

Classical formulation of Grindrod's two-species fitness-gradient dispersal model and its
refinements. Nonnegative densities satisfy reaction–diffusion–advection, with velocities equal
to the gradients of potentials solving `-εᵢ Δφᵢ + φᵢ = Eᵢ`. Positive `εᵢ` gives the elliptic
smoothing relation; zero `εᵢ` gives `φᵢ = Eᵢ` and the actual fecundity gradient as velocity.
Homogeneous Neumann conditions imply zero transport flux. With `BalanceHypotheses`, only the
reaction term changes the spatial integral of each density. The three interaction types are
classified under positive `A₁`, `a₁`, `b₁`, and `b₂`.

The classical interpretation uses spatial C² extensions to the closure of a bounded open connected
nonempty domain, with a $C^1$ boundary and outward normal. Population balance is conditional on the
explicit integral and Gauss–Green hypotheses, rather than an unconditional PDE regularity claim.
This statement assumes the model equations and asserts their refinements; it asserts neither
existence nor uniqueness of solutions.

## Sources

- L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod, and R. A. Van Gorder, "Two-species migration and clustering in two-dimensional domains", Bulletin of Mathematical Biology 79 (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0.
