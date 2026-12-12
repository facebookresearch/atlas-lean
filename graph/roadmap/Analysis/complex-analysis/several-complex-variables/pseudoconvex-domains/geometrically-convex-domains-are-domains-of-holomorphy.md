# Geometrically convex domains are domains of holomorphy

Let $U\subseteq\mathbb C^n$ be a nonempty connected open set. If $U$ contains the real line segment joining each pair of its points, then $U$ is a domain of holomorphy.

Explicitly, let $W\subseteq\mathbb C^n$ be connected and open with $W\not\subseteq U$, and let $V$ be any nonempty open subset of $W\cap U$. Some holomorphic function on $U$ does not agree on $V$ with any holomorphic function on $W$.

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md): convexity is taken over the real scalars in $\mathbb C^n$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness is required of the domain and of the proposed extension region.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): a scalar function is holomorphic on an open set when it is complex differentiable at every point there.

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md): for $a\in W\setminus U$, separate the open convex set $U$ from $\{a\}$ by a real-linear functional $\ell$ with $\ell(z)<\ell(a)$ throughout $U$. The complex-linear functional $L(z)=\ell(z)-i\ell(iz)$ has real part $\ell(z)$.
- [Regularity of operator inversion at an isomorphism](../../../calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md): apply inversion to scalar multiplication on $\mathbb C$ and evaluate at $1$: the reciprocal is holomorphic off zero. Thus $1/(L(a)-L(z))$ is holomorphic on $U$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): if $F$ on $W$ agreed with the reciprocal on $V$, the holomorphic function $(L(a)-L(z))F(z)$ would equal $1$ throughout $W$. At $a$ it equals $0$.

## Related topics

- [Pseudoconvex domains](is-pseudoconvex-domain.md): the hull condition tests compact sets against holomorphic functions, rather than testing real line segments.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=48), v4.5 (December 9, 2026), §2.1, printed p. 48, prose immediately before Exercise 2.1.7. Lebl states the implication in that paragraph. Its proof is posed as an exercise in Exercise 2.1.7. [Definition 2.1.1 and Example 2.1.2, p. 47](https://www.jirka.org/scv/scv.pdf#page=47), give the common-extension definition and a printed proof for the Euclidean ball. The separating-functional argument here is an independent verification.
