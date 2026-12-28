# Bound for the consecutive reflections near a vertex

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $v$ be a vertex and let $\alpha \in (0, \pi)$ be the interior angle of the triangle at $v$.

**Theorem.** Let $(t_n, p_n, j_n, d_n)_{n \in I}$ be a [billiard chain](billiard-chain-in-a-triangle.md) in $Q$, and let $k \ge 1$ be such that
the collisions with the indices $m + 1, \dots, m + k \in I$ all lie on the two sides that end at $v$. Then $(k - 1) \alpha < \pi$; that is,
$k \le \lceil \pi / \alpha \rceil$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)

## Proof depends on

- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md)

## Expansion

A good expansion starts by checking the bound, with its hypothesis on the wedge and its rounding, against the book cited below, where the section
and page are still to be identified. It then has pages for

- the alternation between the two sides at $v$;
- the number of rays from $v$, each at the angle $\alpha$ from the one before, that a line which avoids $v$ can cross.

## Sources

- Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005
  ([doi:10.1090/stml/030](https://doi.org/10.1090/stml/030)),
  for the bound $\lceil \pi / \alpha \rceil$ on the number of reflections in a wedge of angle $\alpha$ (not read; unverified).
