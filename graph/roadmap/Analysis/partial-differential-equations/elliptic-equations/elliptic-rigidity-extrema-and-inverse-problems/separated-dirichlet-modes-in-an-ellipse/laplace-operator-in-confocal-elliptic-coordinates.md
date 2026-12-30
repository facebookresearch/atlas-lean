# Laplace operator in confocal elliptic coordinates

At a regular point of the elliptic coordinates $(\sigma,\tau)$, put $v(\sigma,\tau)=u(x,y)$ for a twice continuously differentiable planar function $u$. The Laplacian is given by

$$(\Delta u)(x,y)=\frac{\partial_{\sigma}^2v+\partial_{\tau}^2v}{c^2(\sinh^2\sigma+\sin^2\tau)}.$$

The formula is a coordinate expression only where the denominator is nonzero.

## Depends on

- [Elliptic coordinates for planar Laplace problems](elliptic-coordinates-for-planar-laplace-problems.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the Jacobian columns of (6.3.10) are the coordinate vectors. Their Euclidean inner product is zero and each squared length is $c^2(\sinh^2\sigma+\sin^2\tau)$.

## Expansion

Attach the general metric-coordinate Laplacian formula (6.3.9), p. 223, used on p. 224 with the two orthogonal coordinate vectors of equal length.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, (6.3.9), p. 223; §6.3.4, (6.3.10)–(6.3.12), p. 224; repeated in §13.3.2, Example 13.3.3(b), (13.3.2), p. 379.
