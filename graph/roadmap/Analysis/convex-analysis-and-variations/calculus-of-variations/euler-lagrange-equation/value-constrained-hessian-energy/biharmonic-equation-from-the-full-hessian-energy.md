# Biharmonic equation from the full Hessian energy

Let $u$ be a real field smooth up to the boundary on a bounded smooth domain $\Omega\subset\mathbb R^n$. If $u$ is stationary for $\frac12\int_\Omega\sum_{i,j}(\partial_i\partial_j u)^2dx$ under compactly supported smooth interior variations, then

$$\Delta^2u=0\qquad\text{in }\Omega.$$

Here $\Delta^2u=\Delta(\Delta u)$, not the square of the scalar function $\Delta u$.

## Depends on

- [Squared Hessian energy of a scalar field](squared-hessian-energy-of-a-scalar-field.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): differentiate the squared Euclidean norm of the array of Hessian entries. The term linear in the variation is the Hessian inner product.
- [Symmetry of the Hessian](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md): smoothness allows interchanging the mixed derivatives in the twice-integrated coefficient.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): two integrations by parts with compactly supported variations produce no boundary term and give the positive bi-Laplacian.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if the continuous bulk coefficient were nonzero, test by the square of a cutoff supported where it has fixed sign.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=326), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.5, second-order Euler–Lagrange expression (10.4.31), Example 10.4.6, (10.4.33)–(10.4.34), p. 316; Lemma 10.3.1, p. 308, for localization of the bulk variation.
