# Paired quadratic equations for parabolic Helmholtz modes

For $k>0$, let $u$ satisfy $\Delta u=-k^2u$. Suppose that on a regular parabolic coordinate rectangle it has a nonzero separated pullback $u\circ\Phi=S(\sigma)T(\tau)$. There is a separation constant $\lambda$ such that

$$S''+k^2(\sigma^2+\lambda)S=0,\qquad T''+k^2(\tau^2-\lambda)T=0.$$

The common parameter is scaled by $k^2$ in both equations. A pair satisfying these equations gives a separated solution on the patch; no boundary conditions or discrete values of $\lambda$ are implicit.

## Depends on

- [Confocal parabolic coordinates in the plane](confocal-parabolic-coordinates-in-the-plane.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Laplace operator in parabolic coordinates](laplace-operator-in-parabolic-coordinates.md): multiply the pullback equation by $\sigma^2+\tau^2$. The two one-variable expressions sum to zero after division at nonzeros of the factors. Fixing a point at which each factor is nonzero also gives its partner equation across the zeros, without dividing there.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=288), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.A.4, (8.A.10)–(8.A.13), p. 278; §6.3.4, (6.3.13)–(6.3.15), pp. 224–225.
