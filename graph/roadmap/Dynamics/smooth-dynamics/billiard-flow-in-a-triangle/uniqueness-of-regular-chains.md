# A phase point has at most one regular billiard chain

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $(z, d) \in \mathbb{C} \times S^1$.

**Theorem.** Any two [regular chains](billiard-chain-in-a-triangle.md) $(t_n, p_n, j_n, d_n)_{n \in \mathbb{Z}}$ and
$(t'_n, p'_n, j'_n, d'_n)_{n \in \mathbb{Z}}$ for $(z, d)$ are equal: $t_n = t'_n$, $p_n = p'_n$, $j_n = j'_n$ and $d_n = d'_n$ for every
$n \in \mathbb{Z}$.

This holds for every phase point, not only for almost every one. For a point outside $Q$ there is no regular chain and the statement is empty.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)

## Proof depends on

- [First exit from a triangle and reflection at a side](first-exit-and-reflection.md),
  for the next collision and, for the opposite direction, the previous one

## Expansion

A good expansion starts by checking the statement, which has no exceptional set, against the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md). It then has a
page for each step: the collision after a given one is determined by the state, so is the collision before it, and the numbering is fixed by $t_0 < 0 < t_1$.

## Sources

The result is derived here. The proof is in the commit message.

- OpenAI, work on billiards in triangles (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
