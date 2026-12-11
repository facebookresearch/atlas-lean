# Laplace operator in parabolic coordinates

Write $v=u\circ\Phi$ for a twice continuously differentiable planar function and the parabolic coordinate map $\Phi$. At $(\sigma,\tau)\ne(0,0)$ the line element and the Laplacian are

$$ds^2=(\sigma^2+\tau^2)(d\sigma^2+d\tau^2),\qquad (\Delta u)\circ\Phi=\frac{v_{\sigma\sigma}+v_{\tau\tau}}{\sigma^2+\tau^2}.$$

Thus the pullback of a harmonic function satisfies the flat Laplace equation in the two coordinate variables on a regular patch.

## Depends on

- [Confocal parabolic coordinates in the plane](confocal-parabolic-coordinates-in-the-plane.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the coordinate derivatives are $(\tau,\sigma)$ and $(\sigma,-\tau)$, orthogonal with the same squared norm. The first-derivative terms in the second-order trace cancel since both components of $\Phi$ are harmonic in $(\sigma,\tau)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=235), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.13)–(6.3.15), pp. 224–225; §8.A.2, (8.A.5), p. 277.
