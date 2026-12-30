# Flow law for the billiard maps of a triangle

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $B_t$, for $t \in \mathbb{R}$, be the [billiard maps](billiard-maps-of-a-triangle.md) of $Q$ and $\mu$ its phase measure.

**Theorem.**

1. Let $(z, d)$ have a [regular chain](billiard-chain-in-a-triangle.md) with the collision times $(t_n)_{n \in \mathbb{Z}}$, and let
   $t \in \mathbb{R}$ with $t \ne t_n$ for every $n$. Then $B_t(z, d)$ has a regular chain, with the collision times $t_n - t$ in the same order,
   and $B_s(B_t(z, d)) = B_{s+t}(z, d)$ for every $s \in \mathbb{R}$.
2. For each $t \in \mathbb{R}$, the set of the points with a regular chain that has $t$ as a collision time has $\mu$-measure $0$.

Consequently, for all $s, t \in \mathbb{R}$, $B_s \circ B_t = B_{s+t}$ outside a $\mu$-null set, which may depend on $s$ and $t$.

## Depends on

- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md)

## Proof depends on

- [A phase point has at most one regular billiard chain](uniqueness-of-regular-chains.md), for the chain of $B_t(z, d)$
- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md),
  for the images of the lines that contain the sides, used in 2
- [Almost every phase point of a triangle has a regular billiard chain](existence-of-regular-chains.md), for the consequence, which is about almost every point

## Expansion

A good expansion starts by checking the consequence, with its exceptional null set, against the
[ergodicity page](../ergodicity-of-irrational-triangle-billiards.md). It then has pages for

- the shift of a regular chain by a time $t$ that is not a collision time, which is part 1;
- the null set of the phase points with a collision at a given time $t$, which is part 2.

## Sources

The result is derived here. The proof is in the commit message.

- OpenAI, work on billiards in triangles (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
