# Laplace operator in parabolic coordinates

Write $v=u\circ\Phi$ for a twice continuously differentiable planar function and the parabolic coordinate map $\Phi$. At $(\sigma,\tau)\ne(0,0)$ the line element and the Laplacian are

$$ds^2=(\sigma^2+\tau^2)(d\sigma^2+d\tau^2),\qquad (\Delta u)\circ\Phi=\frac{v_{\sigma\sigma}+v_{\tau\tau}}{\sigma^2+\tau^2}.$$

Thus the pullback of a harmonic function (one with $\Delta u=0$) satisfies the flat Laplace equation in the two coordinate variables on a regular patch.

## Depends on

- [Confocal parabolic coordinates in the plane](confocal-parabolic-coordinates-in-the-plane.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the columns of $D\Phi$ are $(\tau,\sigma)$ and $(\sigma,-\tau)$. Their Gram matrix is $g=(\sigma^2+\tau^2)I$, so the line element is conformal and on the regular patch $\sqrt{\det g}\,g^{-1}=I$.
- [Laplacian in planar coordinates with a common metric factor](laplacian-in-planar-coordinates-with-a-common-metric-factor.md): apply the lemma with $a=\sigma^2+\tau^2$, which is positive everywhere on the regular patch.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=235), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, general coordinate formula (6.3.9), p. 223; §6.3.4, (6.3.13)–(6.3.15), pp. 224–225; §8.A.2, (8.A.5), p. 277.
