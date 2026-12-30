# First exit from a triangle and reflection at a side

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $z$ be a point of the closed triangle and $d \in S^1$ a direction such that $z + \varepsilon d \in Q$ for all small enough
$\varepsilon > 0$; for $z \in Q$ this holds for every $d$.

**Theorem.**

1. There is exactly one $\tau > 0$ such that $z + t d \in Q$ for $0 < t < \tau$ and $z + \tau d$ is a boundary point of $Q$.
2. Suppose that $p = z + \tau d$ lies on the open side from $v_j$ to $v_{j+1}$, and let $e_j = v_{j+1} - v_j$. Then $d$ is not a real multiple of
   $e_j$, and the reflected direction $d' = (e_j / \overline{e_j}) \, \overline{d}$ satisfies $p + \varepsilon d' \in Q$ for all small enough
   $\varepsilon > 0$.

So a path that starts at a point of the triangle and points into it has a well-defined first exit, and if it exits through an open side, the
reflected path points into the triangle again.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion starts by checking the reflection law against the book cited below, where the section and page are still to be identified, and
gives the first exit from a bounded open convex set and the reflection at a side a page each.

## Sources

- Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005
  ([doi:10.1090/stml/030](https://doi.org/10.1090/stml/030)),
  for the billiard reflection law in a polygon (not read; unverified).
