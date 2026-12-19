# Robin data from a quadratic surface energy

Let $u=g$ on the fixed part $\Sigma$ and take smooth real data $f$, $\alpha$ and $h$. For the functional

$$\Phi[u]=\int_\Omega\left(\tfrac12\|\nabla u\|^2-fu\right)dx+\int_\Gamma\left(\tfrac12\alpha u^2-hu\right)dS,$$

an admissible classical field is stationary precisely when

$$\Delta u=-f\quad\text{in }\Omega,\qquad \partial_\nu u-\alpha u=-h\quad\text{on }\Gamma,$$

where $\partial_\nu u=\nabla u\cdot\nu$ uses the **inward** unit normal. The free-boundary condition is Robin, and reduces to Neumann when $\alpha=0$.

## Depends on

- [Scalar domain functional with a free boundary term](scalar-domain-functional-with-a-free-boundary-term.md)
- [Stationarity with fixed values on part of the boundary](stationarity-with-fixed-values-on-part-of-the-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): negate the outward normal derivative to use the inward convention.

## Proof depends on

- [Stationarity determines the free boundary equation](stationarity-determines-the-free-boundary-equation.md)
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=321), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.1, Example 10.4.1, (10.4.7)–(10.4.10) and the preceding Theorem 10.4.1, p. 311; interior normal convention after (10.3.3), p. 307.
