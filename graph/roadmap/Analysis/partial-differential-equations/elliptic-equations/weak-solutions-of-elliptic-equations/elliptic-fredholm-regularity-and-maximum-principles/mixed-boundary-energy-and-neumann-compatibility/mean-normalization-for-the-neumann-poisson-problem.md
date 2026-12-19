# Mean normalization for the Neumann Poisson problem

Let $D\subset\mathbb R^n$ be a nonempty connected bounded smooth domain. For smooth real data $f$ on $\overline D$ and $h$ on $\partial D$, the Poisson problem with only inward Neumann data,

$$\Delta u=f\quad\text{in }D,\qquad \partial_\nu u=h\quad\text{on }\partial D,$$

has a solution smooth up to the boundary if and only if $\int_D f\,dx+\int_{\partial D}h\,dS=0$. When this holds, solutions differ only by an additive constant. There is exactly one with $\int_Du\,dx=0$.

## Depends on

- [Connected space](../../../../../../Topology/general-topology/connectedness/connected-space.md): the domain is connected in its subspace topology.
- [Spatial mean](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md): subtract $|D|^{-1}\int_Du$ to obtain the unique representative with integral zero.
- [Has Smooth Boundary](../../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): use the negative of the linked outward normal derivative.
- [Surface measure on the boundary](../../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [When constants survive the homogeneous mixed problem](when-constants-survive-the-homogeneous-mixed-problem.md): differences are constants in the pure Neumann case. Subtracting the spatial mean fixes exactly one representative.
- [Green's first identity](../../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): the normal in this problem points inward, opposite to the outward flux.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): on that mean-zero space the gradient norm controls the full Sobolev norm.
- [Sobolev trace theorem on bounded C¹ domains](../../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the bounded trace map makes integration against the smooth boundary datum a bounded functional on the energy space.
- [Completeness of Sobolev spaces on open domains](../../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the mean-zero functions form a closed subspace of the real Sobolev Hilbert space of order one.
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../exists-unique-weak-solution.md): apply the abstract result with the gradient on the mean-zero space and load $v\mapsto-\int_D fv-\int_{\partial D}h\,Tv$. Compatibility annihilates constants, so the identity extends from mean-zero tests to all $H^1$ tests. This supplies weak existence, not boundary regularity.

## Expansion

The [mean-zero Neumann Green representation](mean-zero-neumann-green-representation.md) shows why the constant-volume correction term drops out for an existing classical solution with zero spatial mean. To conclude smooth solvability from the variational argument, a Neumann boundary regularity result for smooth data is still needed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=260), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.1.1, Theorem 7.1.2(i)–(ii), (7.1.6)–(7.1.9) and Remark 7.1.1, p. 250; inward-normal flux formula (7.2.2), p. 251. Ivrii derives the necessary flux condition, states sufficiency without proof, and states uniqueness modulo constants and the zero-mean normalization. The mean-zero variational argument listed above independently gives weak existence, not classical boundary regularity.
