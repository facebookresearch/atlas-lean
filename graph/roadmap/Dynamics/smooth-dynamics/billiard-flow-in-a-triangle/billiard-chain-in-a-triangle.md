# Billiard chain in a triangle

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the interior of their convex hull. For
$j \in \{0, 1, 2\}$ write $e_j = v_{j+1} - v_j$. The open side $j$ is the segment from $v_j$ to $v_{j+1}$ without its end points, and the
**reflection of directions** at that side is

$$R_j \colon S^1 \to S^1, \qquad R_j(d) = \frac{e_j}{\overline{e_j}} \, \overline{d}.$$

Let $I \subseteq \mathbb{Z}$ be an interval of integers. A **billiard chain** in $Q$ over $I$ gives, for each $n \in I$, a collision time
$t_n \in \mathbb{R}$, a collision point $p_n \in \mathbb{C}$, a side index $j_n \in \{0, 1, 2\}$ and an outgoing direction $d_n \in S^1$,
such that

- $p_n$ lies on the open side $j_n$, for $n \in I$;
- $t_n < t_{n+1}$, $p_{n+1} = p_n + (t_{n+1} - t_n) d_n$ and $p_n + (t - t_n) d_n \in Q$ for $t_n < t < t_{n+1}$, whenever
  $n, n + 1 \in I$;
- $d_n = R_{j_n}(d_{n-1})$ whenever $n - 1, n \in I$.

A **regular chain** for a point $z \in \mathbb{C}$ and a direction $d \in S^1$ is a billiard chain over $\mathbb{Z}$ such that $t_n$ is unbounded
above as $n \to \infty$ and unbounded below as $n \to -\infty$, $t_0 < 0 < t_1$, $z = p_0 - t_0 d_0$ and $d = d_0$. In that case
$z \in Q$.

The point moves at unit speed along straight segments inside the triangle and is reflected at the sides, with equal angles of incidence and
reflection; a chain never meets a vertex. The numbering puts the time $0$ strictly between the collisions $0$ and $1$.

## Depends on

None.

## Expansion

A good expansion starts by checking this definition against the setting on the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md): the
numbering of the sides and of the collisions, the strict inequalities $t_0 < 0 < t_1$, the unbounded collision times and the rule for the outgoing direction. A page for chains over an
interval $I$ and one for regular chains may then replace this page.

## Sources

The regular chains, which are the case $I = \mathbb{Z}$, are those of the setting on the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md), written
out here. The chains over other intervals are defined here, for use on the pages of this folder.

- OpenAI, work on billiards in triangles (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
