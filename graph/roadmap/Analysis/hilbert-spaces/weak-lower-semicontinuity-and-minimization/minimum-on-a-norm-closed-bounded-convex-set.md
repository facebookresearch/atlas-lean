# Minimisation on a norm-closed bounded convex set

Let $C$ be a nonempty, norm-closed, bounded convex subset of a Hilbert space $H$. Suppose $F:C\to\mathbb R$ is convex and lower semicontinuous in the norm topology on $C$. There are $m\in\mathbb R$ and $u\in C$ with $F(u)=m\le F(v)$ for every $v\in C$. Under strict convexity the point attaining $m$ is unique.

## Depends on

- [Sequentially bounded sets](../../banach-spaces/duality-and-weak-topologies/f-spaces/is-bounded-set.md)
- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Convex and strictly convex functions](convex-and-strictly-convex-functions.md)
- [Norm lower semicontinuity and weak sequential lower semicontinuity](sequential-lower-semicontinuity.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Minimisation on a weakly closed bounded set](minimum-on-a-weakly-closed-bounded-set.md)
- [Mazur's lemma in the textbook phrasing](../../banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su-2.md)

## Expansion

Attach the weak-closure and lower-semicontinuity inputs on the relative domain and the strict-convexity uniqueness input for Theorem 8.49 (§8.6, pp. 210–211); the theorem states uniqueness without a separate proof there.

- Prove that a norm-[closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) [convex](../../../Geometry/convex-geometry/convex-set.md) subset of a [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md) is closed in the weak topology (stated without proof in Hunter and Nachtergaele, 2001, §8.6, paragraph after Theorem 8.48, p. 210).
- Prove that a [convex function](convex-and-strictly-convex-functions.md) on a norm-[closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) [convex](../../../Geometry/convex-geometry/convex-set.md) subset $C$ of a [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md) that is [lower semicontinuous](sequential-lower-semicontinuity.md) for the norm on $C$ is weakly sequentially lower semicontinuous on $C$ (stated without proof in Hunter and Nachtergaele, 2001, §8.6, paragraph after Theorem 8.48, p. 210, referring to Exercise 8.19).
- Prove that if $K$ is a nonempty [bounded](../../banach-spaces/duality-and-weak-topologies/f-spaces/is-bounded-set.md) subset of a [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md) $H$, closed in the weak topology, and $F:K\to\mathbb R$ is weakly sequentially [lower semicontinuous](sequential-lower-semicontinuity.md), then there are $m\in\mathbb R$ and $u\in K$ with $F(u)=m\le F(v)$ for every $v\in K$ ([Minimisation on a weakly closed bounded set](minimum-on-a-weakly-closed-bounded-set.md)).

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.6, Theorem 8.49, p. 211](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=25) (attainment and the strict-convexity uniqueness clause; nonemptiness, implicit in attainment, is explicit here). The [discussion after Theorem 8.48, p. 210](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=24) gives the weak-closure and lower-semicontinuity background; it is not a separate proof of uniqueness on this domain.

## Related topics

- [Weak lower semicontinuity of norm lower semicontinuous convex functions](weak-lower-semicontinuity-of-convex-functions.md)
- [Existence and uniqueness of the nearest point](../hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md)
