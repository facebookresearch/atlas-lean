# A holomorphically convex proper domain is a domain of holomorphy

Let $U\subsetneq\mathbb C^n$ be a domain in which the relative holomorphic hull of every relatively compact subset is relatively compact in $U$. Then $U$ is a domain of holomorphy: there are no nonempty open sets $V,W$ with $V\subseteq U\cap W$, $W$ connected and not contained in $U$, for which every holomorphic function on $U$ agrees on $V$ with a holomorphic function on $W$.

## Depends on

- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Pseudoconvex domains](../is-pseudoconvex-domain.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): control the tail of the separating-function series on each compact set in the exhaustion.
- [Weierstrass convergence theorem in several variables](../../locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): the sum is holomorphic by locally uniform convergence.
- [Ends of locally compact spaces](../../../../../Topology/compactness/ends-of-locally-compact-spaces.md): use only the compact-exhaustion statement, with interiors covering the domain so every compact subset lies in one stage.
- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the $2^{-k}$ bounds control the tail on earlier compact sets and at earlier chosen points.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): a proposed extension agreeing on an open part of the overlap agrees throughout its connected component there.

## Expansion

Attach the compact exhaustion by sets equal to their relative hulls and the separating functions that force blow-up along points of the chosen overlap component approaching its boundary in $W$ (Theorem 2.6.3, p. 101; Exercise 2.6.14, p. 102).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.6, Theorem 2.6.3, pp. 100–101; Definition 2.6.1, p. 98. See also §2.1, Definition 2.1.1, p. 47.
