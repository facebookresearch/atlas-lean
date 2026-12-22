# The planar Laplacian in polar coordinates

Let $U$ be twice continuously differentiable near $(r\cos\theta,r\sin\theta)$, with $r>0$, and set $u(r,\theta)=U(r\cos\theta,r\sin\theta)$. Then

$$ (U_{xx}+U_{yy})(r\cos\theta,r\sin\theta)=u_{rr}(r,\theta)+\frac{1}{r}u_r(r,\theta)+\frac{1}{r^2}u_{\theta\theta}(r,\theta). $$

## Depends on

- [Dirichlet boundary data in polar coordinates on the unit disc](boundary-data-in-polar-coordinates.md): the radius and angle convention; the differential identity itself is local at positive radius.
- [Laplacian](../../../../Biology/pattern-formation/chemotaxis-aggregation-and-swarming/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/laplacian.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): here of order two near the point in Cartesian coordinates.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): differentiate the polar expression in $r$ and $\theta$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): the angular derivative also differentiates the coordinate factors.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): combine the two mixed terms.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the squared sine and cosine sum to one when the two second derivatives are combined.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.10.1, pp. 264–265, from the derivatives of the polar coordinate map to the displayed polar Laplacian.
