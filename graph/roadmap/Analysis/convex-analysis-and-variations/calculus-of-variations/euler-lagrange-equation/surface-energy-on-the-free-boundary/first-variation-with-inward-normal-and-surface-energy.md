# First variation with inward normal and surface energy

For the scalar bulk and surface functional, let $\eta$ vanish on the fixed part of the boundary. Denote by $\nu$ the unit normal pointing into $\Omega$, by $L_z$ the scalar derivative and by $L_p$ the gradient in the last argument of $L$. Evaluate these at $(x,u(x),\nabla u(x))$ and $M_z$ at $(x,u(x))$. For smooth data the first variation is

$$\delta\Phi[u;\eta]=\int_\Omega (L_z-\operatorname{div}_x L_p)\eta\,dx+\int_\Gamma (M_z-L_p\cdot\nu)\eta\,dS.$$

The divergence acts on the composed field $x\mapsto L_p(x,u(x),\nabla u(x))$.

## Depends on

- [Scalar domain functional with a free boundary term](scalar-domain-functional-with-a-free-boundary-term.md)
- [Stationarity with fixed values on part of the boundary](stationarity-with-fixed-values-on-part-of-the-boundary.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): the inward normal used here is the negative of the outward normal.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiate the volume and surface integrals along the scalar variation parameter; smooth data on the compact closure give integrable derivative bounds.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): apply the scalar Gauss formula to the field $\eta L_p$ with outward normal $-\nu$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §10.3.1, (10.3.2)–(10.3.3), p. 307, and §10.4.1, pp. 310–311](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=317), University of Toronto APM346, 7 June 2021 snapshot. The displayed first variation combines the bulk integration by parts with variation of the surface term in (10.4.4). The integration set is the free patch, as in (10.4.2) and the text preceding (10.4.5), not the boundary of that patch as the subscript in (10.4.5) reads.
