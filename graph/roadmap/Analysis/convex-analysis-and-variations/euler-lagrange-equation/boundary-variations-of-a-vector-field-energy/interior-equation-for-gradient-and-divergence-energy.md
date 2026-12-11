# Interior equation for gradient and divergence energy

For the quadratic vector-field energy $\Phi[u]=\tfrac12\int_\Omega(\alpha|Du|^2+\beta|\operatorname{div}u|^2)\,dx$ with constant coefficients, let $\eta$ vanish on the boundary. The first variation is

$$\delta\Phi[u;\eta]=\int_\Omega[-\alpha\Delta u-\beta\nabla(\operatorname{div}u)]\cdot\eta\,dx.$$

Thus a smooth stationary field satisfies $-\alpha\Delta u-\beta\nabla(\operatorname{div}u)=0$ in $\Omega$, where the Laplacian acts componentwise.

## Depends on

- [Gradient and divergence energy of a vector field](gradient-and-divergence-energy-of-a-vector-field.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [Strict derivative of the squared norm](../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): differentiate the squared norms of the matrix of partial derivatives and of its trace.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): integrate by parts on each component; the zero boundary variation kills the boundary integral.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): test each continuous bulk component by bumps supported near an interior point, as in Lemma 10.3.1.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, component equations (10.4.11), Example 10.4.2(a), (10.4.12)–(10.4.14), p. 312; §§10.3.1–2, integration by parts (10.3.3), Lemma 10.3.1, pp. 307–308.
