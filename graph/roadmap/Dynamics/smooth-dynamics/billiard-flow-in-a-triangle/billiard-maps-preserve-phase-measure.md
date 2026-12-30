# The billiard maps of a triangle preserve phase measure

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $B_t$, for $t \in \mathbb{R}$, be the [billiard maps](billiard-maps-of-a-triangle.md) of $Q$ and $\mu$ its phase measure.

**Theorem.** For every $t \in \mathbb{R}$ the map $B_t$ is equal to a Borel map outside a $\mu$-null set, and it preserves $\mu$: for every Borel
set $A \subseteq \mathbb{C} \times S^1$, the set $B_t^{-1}(A)$ is $\mu$-measurable and $\mu(B_t^{-1}(A)) = \mu(A)$.

## Depends on

- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md)

## Proof depends on

- [Almost every phase point of a triangle has a regular billiard chain](existence-of-regular-chains.md)
- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md),
  for $B_t$ on the set where the sequence of sides met between the times $0$ and $t$ is a given one
- [Flow law for the billiard maps of a triangle](flow-law-of-the-billiard-maps.md),
  for the inverse $B_{-t}$ of $B_t$ outside a null set

## Expansion

A good expansion starts by checking the statement against the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md) and against
Chapter 6 of the book cited below, where the theorem and the page with the invariant measure are still to be identified. It then has pages for

- the set of phase points whose sequence of sides met between the times $0$ and $t$ is a given one, its measurability, and the formula for $B_t$ on
  it;
- the invariance of area times $d\theta$ under that formula, and the passage from these countably many sets to $B_t$.

## Sources

The result is derived here. The proof is in the commit message. The following reference is for comparison only.

- I. P. Cornfeld, S. V. Fomin and Ya. G. Sinai, *Ergodic Theory*, Grundlehren der mathematischen Wissenschaften 245, Springer,
  1982, Chapter 6, for the invariant measure of a billiard flow (not read; unverified).
