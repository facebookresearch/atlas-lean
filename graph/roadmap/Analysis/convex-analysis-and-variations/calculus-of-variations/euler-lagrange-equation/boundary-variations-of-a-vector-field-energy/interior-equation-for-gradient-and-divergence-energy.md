# Interior equation for gradient and divergence energy

For the quadratic vector-field energy $\Phi[u]=\tfrac12\int_\Omega(\alpha|Du|^2+\beta|\operatorname{div}u|^2)\,dx$ on a smooth bounded domain $\Omega\subset\mathbb R^n$, take $u,\eta:\overline\Omega\to\mathbb R^n$ smooth, $\alpha,\beta\in\mathbb R$ constant, and $\eta=0$ on $\partial\Omega$. The first variation is

$$\delta\Phi[u;\eta]=\int_\Omega[-\alpha\Delta u-\beta\nabla(\operatorname{div}u)]\cdot\eta\,dx.$$

Thus a smooth stationary field satisfies $-\alpha\Delta u-\beta\nabla(\operatorname{div}u)=0$ in $\Omega$, where the Laplacian acts componentwise.

## Depends on

- [Gradient and divergence energy of a vector field](gradient-and-divergence-energy-of-a-vector-field.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): use the Euclidean inner product on the array of Jacobian entries and the ordinary square of its trace. The integrand along $u+s\eta$ is a quadratic polynomial in $s$ with integrable coefficients, so integrating its linear coefficient gives the first variation.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): write $P_{kj}=\alpha\partial_j u_k+\beta(\operatorname{div}u)\delta_{kj}$. Apply the divergence formula to the field with $j$th component $\sum_kP_{kj}\eta_k$. The product rule yields the bulk coefficient $-\sum_j\partial_jP_{kj}$; the flux vanishes because $\eta=0$ on the boundary.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if one continuous bulk component is nonzero at an interior point, choose a smooth cutoff equal to one on a smaller closed ball and supported in a neighborhood where that component has fixed strict sign. Its square times the corresponding coordinate vector is an admissible test with nonzero pairing, as in Lemma 10.3.1.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, component equations (10.4.11), Example 10.4.2(a), (10.4.12)–(10.4.14), p. 312; §§10.3.1–2, integration by parts (10.3.3), Lemma 10.3.1, pp. 307–308.
