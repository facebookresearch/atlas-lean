# Divergence form of the Euclidean Laplacian in a chart

Let $x=\Phi(q)$ be a smooth coordinate diffeomorphism between open sets of $\mathbb R^n$, $n\ge1$. Write $J=D\Phi$, $g_{jk}=\partial_j\Phi\cdot\partial_k\Phi$, $(g^{jk})=(g_{jk})^{-1}$ and $w=\sqrt{\det(g_{jk})}$. For a real $C^2$ function $u$ on the image, put $U=u\circ\Phi$. With $\Delta_x=\sum_i\partial_{x_i}^2$ one has

$$(\Delta_x u)\circ\Phi=\frac{1}{w}\sum_{j=1}^n \partial_j\!\left(w\sum_{k=1}^n g^{jk}\partial_k U\right).$$

The derivative acts on the density and inverse metric as well as the derivative of $U$. Orthogonality of the coordinate directions is not required.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Coordinate expression of a Riemannian metric](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): here the Cartesian data have order two on an open set.

## Proof depends on

- [Gradient pairing and volume in Euclidean chart coordinates](gradient-pairing-and-volume-in-euclidean-chart-coordinates.md): transform the volume element and the two gradient factors in the compactly supported test identity.
- [Green's first identity](../../green-s-identities-and-green-s-functions/first-green-identity.md): choose a test supported inside a ball in the chart image. The boundary term vanishes, giving $\int (\Delta_xu)v=-\int\nabla_xu\cdot\nabla_xv$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): work locally in a coordinate box. The integrands with a compactly supported test are integrable, so each coordinate integral can be taken first.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): on each line integrate the derivative of the product of the test with the weighted flux. Its endpoint terms vanish. The resulting integration-by-parts sign cancels the minus sign in Green’s first identity.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if the two continuous expressions differed at an interior point, they would differ with fixed sign on a small ball. Test by the square of a smooth cutoff supported there and equal to one near the point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=233), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, (6.3.9) and the test-function calculation, p. 223; §6.3.1, (6.3.4), pp. 220–221, fixes the sign convention.
