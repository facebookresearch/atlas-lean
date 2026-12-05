# The proximal map of a lower semicontinuous convex function

Let H be a real Hilbert space, identify it with its continuous dual by real Riesz, let f∈Γ0(H), and λ>0. Every quadratic regularization has a unique finite minimizer prox_(λf)(v), and x equals that minimizer iff (v-x)/λ∈∂f(x). Indicators of nonempty closed convex sets give the nearest-point projection, and finite constants give the identity. The finite-dimensional instances are the same proximal maps.

## Proof sketch

An affine minorant bounds the regularized infimum below. The exact midpoint gap makes a minimizing sequence Cauchy, and completeness plus lower semicontinuity gives the unique minimum. Testing a line segment proves its supporting subgradient; Fenchel–Young equality gives the converse quadratic lower bound. Indicator and constant examples are the corresponding direct minimum calculations.

## Depends on

- [Proper lower semicontinuous convex functions](../subdifferential-calculus/sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)
- [Subdifferential of a convex function](../subdifferential-calculus/convex-subdifferential.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Existence and uniqueness of the quadratic regularized minimum](../proximal-and-moreau-calculus/quadratic-minimization/quadratic-minimum-exists-unique.md)
- [The subgradient and Fenchel–Young characterization of the proximal minimum](../proximal-and-moreau-calculus/quadratic-minimization/quadratic-minimum-subgradient-characterization.md)
- [The quadratic minimum of an indicator is the convex projection](../proximal-and-moreau-calculus/quadratic-minimization/indicator-quadratic-minimum-projection.md)
- [The quadratic minimum of a constant is the input point](../proximal-and-moreau-calculus/quadratic-minimization/constant-quadratic-minimum-identity.md)
- [Equality in Fenchel–Young is subgradient membership](../proximal-and-moreau-calculus/fenchel-young-and-hilbert-duality/fenchel-young-equality-subgradient.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §2.c p.277; §3.a–3.d pp.278–279; full §4.a proof pp.280–281.

## Background

- [Variational inequality for the convex projection](../../hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md): the indicator case: variational inequality for the projection onto a closed convex set.
- [Nearest points coincide with the convex projection](../../hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md): the indicator case: nearest points coincide with the projection.

- J.-J. Moreau, "Proximité et dualité dans un espace hilbertien", *Bulletin de la Société Mathématique de France* 93:273–299, 1965, <http://www.numdam.org/item/BSMF_1965__93__273_0/>, §3.a (Proposition: strict minimum), §3.b (notation $\operatorname{prox}_f$), §3.d (projection example) and §4.a (Proposition: $z = x + y$ with $f(x) + f^*(y) = \langle x, y\rangle$ iff $x = \operatorname{prox}_f z$)
- N. Parikh and S. Boyd, "Proximal algorithms", *Foundations and Trends in Optimization* 1(3), 2014, author version <https://web.stanford.edu/~boyd/papers/prox_algs.html>, §1.1, formulas (1.1)–(1.2), and §3.2 (finite-dimensional case)
