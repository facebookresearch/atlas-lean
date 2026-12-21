# Noncompactness of a nonempty holomorphic zero set in dimension at least two

Let $n\ge2$, let $U\subseteq\mathbb C^n$ be a nonempty connected open set, and let $f:U\to\mathbb C$ be holomorphic, meaning complex Fréchet differentiable at every point of $U$. If $Z=\{z\in U:f(z)=0\}$ is nonempty, then $Z$ is not compact. This applies even if $U$ is bounded: the conclusion is failure of compactness, not unboundedness of $Z$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): $U$ is open in the usual topology of $\mathbb C^n$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the ambient open set is a domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative defining holomorphicity is complex linear.
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness refers to the zero set with its subspace topology.

## Proof depends on

- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [Preconnectedness of convex sets](preconnectedness-of-convex-sets.md)
- [Nonempty clopen subsets of a preconnected space](nonempty-clopen-subsets.md)
- [Noncompactness of normed spaces over infinite fields](noncompactness-of-nontrivial-normed-spaces.md)
- [Connectedness of the nonvanishing locus](is-connected-set-of-ne-zero.md): for a function not identically zero.
- [Restricting differentiability to a subset](restricting-differentiability-to-a-subset.md)
- [Differentiability of pointwise inverses away from zero](differentiability-of-pointwise-inverses.md)
- [Hartogs extension theorem](../hartogs-extension-theorem/hartogs-extension.md): extension across a compact set with connected complement in the domain.
- [Differentiability of pointwise products on a set](differentiability-of-pointwise-products.md)
- [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Identity principle for analytic functions on a connected set](../../analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Related topics

- [Unbounded fibres of entire functions](not-is-bounded-preimage-singleton.md): in a finite-dimensional complex normed space of dimension at least two, every nonempty fibre of an entire scalar-valued function is unbounded.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the manifold formulation.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=136), v4.5 (December 9, 2026), §4.3, Corollary 4.3.2 and the reciprocal argument immediately preceding it, p. 136; the compact-hole Hartogs theorem is Theorem 4.3.1, pp. 135–136.
- Pinned Mathlib: [differentiability of the reciprocal on a nonvanishing locus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L759-L760 "DifferentiableOn.inv").
- Pinned Mathlib: [differentiability of a pointwise product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L223-L224 "DifferentiableOn.mul").
