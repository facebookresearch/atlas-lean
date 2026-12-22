# Normal and tangential tests on a free boundary patch

Consider a smooth stationary field for $\tfrac12\int_\Omega(\alpha|Du|^2+\beta|\operatorname{div}u|^2)\,dx$ and a free boundary patch with inward unit normal $\nu$. Write $T=\alpha\partial_\nu u+\beta(\operatorname{div}u)\nu$. If the admissible variation traces are arbitrary multiples of $\nu$, the boundary condition is $T\cdot\nu=0$. If instead they are arbitrary tangent vectors, satisfying $\eta\cdot\nu=0$, the boundary condition for $\alpha\ne0$ is $\partial_\nu u\parallel\nu$. Here parallel means a scalar multiple (possibly zero). These are alternative test classes, not two conditions imposed simultaneously.

## Depends on

- [Boundary term for gradient and divergence energy](boundary-term-for-gradient-and-divergence-energy.md): fixes the smooth domain, stationary field and variations supported away from the complement of the boundary patch.
- [Gradient and divergence energy of a vector field](gradient-and-divergence-energy-of-a-vector-field.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): use the inward unit normal, the negative of the outward one; tangent vectors are perpendicular to this line independently of its orientation.

## Proof depends on

- [Boundary term for gradient and divergence energy](boundary-term-for-gradient-and-divergence-energy.md): stationarity says the boundary vector annihilates only the allowed test directions; the divergence term is already normal.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): in a boundary chart extend $\nu$ smoothly by using the normalized gradient of a defining function with the inward sign. Localize by a nonnegative bump supported in the chart. For normal tests multiply the bump by $\nu$; for tangent tests multiply it by $e-(e\cdot\nu)\nu$ with $e$ a constant vector. Any nonzero allowed component at the chosen point can thus be paired with a trace of fixed sign on a smaller patch, using the same surface-measure argument as for the unrestricted pairing.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, Example 10.4.2(c), (10.4.17)–(10.4.18), pp. 312–313, with the boundary pairing (10.4.15), p. 312.
