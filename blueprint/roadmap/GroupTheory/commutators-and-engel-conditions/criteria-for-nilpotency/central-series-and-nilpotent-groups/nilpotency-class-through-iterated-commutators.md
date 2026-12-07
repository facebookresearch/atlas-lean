# Nilpotency class at most m through iterated commutators

Let $G$ be a group and $m \ge 0$. Then $Z_m(G) = G$ for the upper central series, so that $G$ is nilpotent of class at most $m$, if and only if

$$
[\cdots[[g_1, g_2], g_3], \ldots, g_{m+1}] = 1 \quad \text{for all } g_1, \ldots, g_{m+1} \in G,
$$

where $[x, y] = x y x^{-1} y^{-1}$ and the left-normed commutator of a single element $g_1$ is $g_1$ itself. For $m = 0$ the condition says that $G$ is trivial, and for $m = 1$ that $G$ is abelian.

## Expansion

Statement prerequisites:

- [Upper central series](upper-central-series.md), for $Z_m(G)$
- [Nilpotent group](../../nilpotent-group.md), for nilpotency, so that the statement bounds the class
- [Abelian group](../../../group-basics/abelian-group.md), for the case $m = 1$

Proof prerequisites:

- [Upper central series](upper-central-series.md), by induction, using that $x \in Z_{i+1}(G)$ exactly when $[x, y] \in Z_i(G)$ for all $y$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 6.15, p. 94.
