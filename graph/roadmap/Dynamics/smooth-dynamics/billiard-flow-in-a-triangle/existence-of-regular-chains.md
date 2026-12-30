# Almost every phase point of a triangle has a regular billiard chain

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $E \subset \mathbb{C}$ be the set of images of the vertices under the isometries of $\mathbb{C}$ that are products of reflections in the
lines that contain the sides.

**Theorem.** Let $z \in Q$ and $d \in S^1$ be such that the line $z + \mathbb{R} d$ contains no point of $E$. Then $(z, d)$ has a
[regular chain](billiard-chain-in-a-triangle.md).

Consequently almost every point of $\mathbb{C} \times S^1$, for the [phase measure](billiard-maps-of-a-triangle.md) $\mu$, has a regular chain.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md), for $\mu$

## Proof depends on

- [First exit from a triangle and reflection at a side](first-exit-and-reflection.md),
  for the construction of the next collision and, for the opposite direction, of the previous one
- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md),
  to see that no collision point is a vertex
- [Bound for the consecutive reflections near a vertex](reflections-near-a-vertex.md),
  to exclude an accumulation of collision times
- [The lines through the reflected vertices of a triangle are a null set](lines-through-unfolded-vertices.md), for the consequence

## Expansion

A good expansion starts by checking the consequence against the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md) and against
Chapter 6 of the book cited below, where the locator is still to be found. The theorem for a given line $z + \mathbb{R} d$ is to be checked in the same way. It then has pages for

- the chain without end in both directions for a phase point as in the theorem;
- the fact that the collision times of such a chain are unbounded in both directions.

## Sources

The result is derived here. The proof is in the commit message. The following reference is for comparison only.

- I. P. Cornfeld, S. V. Fomin and Ya. G. Sinai, *Ergodic Theory*, Grundlehren der mathematischen Wissenschaften 245, Springer,
  1982, Chapter 6 (not read; unverified).
