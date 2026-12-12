# Mass conservation and the well-mixed closure

Classical solutions of the bulk–surface
oligomerization system conserve the total number of ligand molecules for all nonnegative times.
Independently, classical solutions of the well-mixed reduced model conserve
`U(t) |Ω| + membraneMass(t)`. Its cytosolic balance is
`|Ω| U'(t) = -∫Γ bindingFlux(U(t), a₁, aN)`. Conservation expresses `U(t)` as the
domain-volume inverse times initial total mass minus membrane mass, yielding a closed nonlocal
reaction–diffusion system on the membrane.

The displayed separate dimer equation contains `a₃`, so this formulation uses `N ≥ 3`; the
intermediate range is empty for `N = 3`. A smooth signed-distance neighbourhood represents the
source's bounded smooth boundary. Nonempty finite positive bulk volume, finite surface area, and
classical spatial and temporal regularity are explicit; they ensure the mass integrals are finite.
The concentration fields are real valued with no sign restriction (the source takes all parameters
and variables to be non-negative). Ambient extensions represent the boundary trace and induced
Laplace–Beltrami operator. The reduced model has its own evolving cytosolic concentration and
imposes neither the finite-diffusion bulk equation nor its Robin condition. This states the source's
well-mixed reduction, without asserting convergence as cytosolic diffusivity tends to infinity.

## Sources

- L. M. Stolerman, M. Getz, S. G. Llewellyn Smith, M. Holst, P. Rangamani, "Stability Analysis of a Bulk–Surface Reaction Model for Membrane Protein Clustering", Bulletin of Mathematical Biology 82 (2020), 30, https://doi.org/10.1007/s11538-020-00703-4. Model equations, Proposition 2.1 and "System Reduction when Dᵤ → ∞" in Section 2 of the arXiv version: https://doi.org/10.48550/arXiv.1908.05214.
