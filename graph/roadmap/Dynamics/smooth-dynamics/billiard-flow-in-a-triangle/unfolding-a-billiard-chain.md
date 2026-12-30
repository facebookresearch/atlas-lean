# Unfolding a billiard chain into a straight line

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. For $j \in \{0, 1, 2\}$ let $\rho_j \colon \mathbb{C} \to \mathbb{C}$ be the reflection in the line through $v_j$ and $v_{j+1}$.

**Theorem.** Let $(t_n, p_n, j_n, d_n)_{n \in I}$ be a [billiard chain](billiard-chain-in-a-triangle.md) in $Q$ over an interval $I$ of
integers, let $m, m + k \in I$ with $k \ge 0$, and let $g = \rho_{j_{m+k}} \circ \cdots \circ \rho_{j_{m+1}}$, the identity for $k = 0$. Then for
every $t \in \mathbb{R}$

$$p_{m+k} + (t - t_{m+k}) \, d_{m+k} = g\bigl(p_m + (t - t_m) \, d_m\bigr).$$

So on each interval between two collisions the billiard path is the image of one straight line, the continuation of an earlier segment, under a
product of the reflections in the sides that the path has met in between. The isometry $g$ depends only on the sequence of these sides.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the unfolding of trajectories against the book cited below, where the section and page are still to be
identified. It then has a page for the reflection $\rho_j$ and its linear part $R_j$, and one for the step from one collision to the next, from which
the theorem follows by induction.

## Sources

- Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005
  ([doi:10.1090/stml/030](https://doi.org/10.1090/stml/030)),
  for the unfolding of billiard trajectories (not read; unverified).
