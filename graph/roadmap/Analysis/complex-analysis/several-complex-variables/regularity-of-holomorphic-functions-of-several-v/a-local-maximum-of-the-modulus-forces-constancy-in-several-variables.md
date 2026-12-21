# A local maximum of the modulus forces constancy in several complex variables

Let $U$ be a connected open subset of $\mathbb C^n$, and let $f:U\to\mathbb C$ be holomorphic. Suppose $a\in U$ has a neighborhood $V\subseteq U$ on which $|f(z)|\le |f(a)|$. Then $f(z)=f(a)$ for every $z\in U$. The inequality is not required to be strict or to hold outside $V$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy means complex Fréchet differentiability at every point of the open domain.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the conclusion concerns the whole connected domain.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the local bound need only hold on some open ball about the specified point; the modulus is the Euclidean distance to zero in the target plane.

## Proof depends on

- [Iterated Deriv comp line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): choose an open polydisc $D_1\times\cdots\times D_n$ centered at $a$ inside $V$. On each coordinate line the restriction is holomorphic: at every point its first derivative is the complex derivative evaluated on that coordinate vector.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): apply the one-variable case on successive coordinate discs. Suppose the first $j$ coordinates may vary arbitrarily in their discs, with the remaining coordinates fixed at $a$, without changing the value $f(a)$. For any such choice vary coordinate $j+1$. The slice has value $f(a)$ at its center, and its modulus is bounded by $|f(a)|$ everywhere on that disc. The maximum principle makes the slice constant. Starting with $j=0$ gives $f=f(a)$ on the full polydisc.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the holomorphic maps $f$ and $z\mapsto f(a)$ agree on a nonempty open set, so they agree on $U$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=25), v4.5 (December 9, 2026), §1.2, Theorem 1.2.8 and proof, p. 25. The proof uses the identity theorem (Theorem 1.2.7 on the same page) after applying the planar maximum principle one coordinate at a time.
- Pinned Mathlib: [constancy on a preconnected open set under a maximum on the whole set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/AbsMax.lean#L276-L289) and [constancy near the point under a local maximum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/AbsMax.lean#L350-L360). Both allow more general source and target spaces; the former assumes a maximum on the entire set, and the latter concludes constancy only near the point.
