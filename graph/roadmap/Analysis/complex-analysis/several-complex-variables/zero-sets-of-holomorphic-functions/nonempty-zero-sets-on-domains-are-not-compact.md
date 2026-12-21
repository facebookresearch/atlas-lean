# A nonempty zero set of one holomorphic function is not compact in complex dimension at least two

Let $n\ge2$, let $U\subseteq\mathbb C^n$ be a nonempty connected open set, and let $f:U\to\mathbb C$ be holomorphic. If $Z=\{z\in U:f(z)=0\}$ is nonempty, then $Z$ is not compact. This applies even if $U$ is bounded: the conclusion is failure of compactness, not unboundedness of $Z$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): $U$ is open in the usual topology of $\mathbb C^n$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the ambient open set is a domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative defining holomorphicity is complex linear.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness refers to the zero set with its subspace topology.

## Proof depends on

- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md): if $f$ vanishes identically, then $Z=U$. A nonempty open subset of $\mathbb C^n$ cannot be compact: if it were, it would also be closed, and hence all of the connected, noncompact space $\mathbb C^n$.
- [Is Connected set Of ne zero](is-connected-set-of-ne-zero.md): otherwise $U\setminus Z$ is a nonempty connected open set.
- [Hartogs extension theorem](../hartogs-extension-theorem/hartogs-extension.md): if $Z$ were compact, Hartogs extension across $Z$ would give a holomorphic $F$ on $U$ agreeing with $1/f$ on $U\setminus Z$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the holomorphic product $fF$ is one on the nonempty open complement, hence one throughout $U$. This is impossible at a zero of $f$.

## Related topics

- [Not is Bounded preimage singleton](not-is-bounded-preimage-singleton.md): in a finite-dimensional complex normed space of dimension at least two, every nonempty fibre of an entire scalar-valued function is unbounded.

## Expansion

Attach the rules for holomorphy of a reciprocal on its nonvanishing locus and of a product on an open set, used in the reciprocal argument for Lebl, §4.3, Corollary 4.3.2, p. 136.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=136), v4.5 (December 9, 2026), §4.3, Corollary 4.3.2 and the reciprocal argument immediately preceding it, p. 136; the compact-hole Hartogs theorem is Theorem 4.3.1, pp. 135–136.
- Pinned Mathlib: [differentiability of the reciprocal on a nonvanishing locus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L759-L760 "DifferentiableOn.inv").
