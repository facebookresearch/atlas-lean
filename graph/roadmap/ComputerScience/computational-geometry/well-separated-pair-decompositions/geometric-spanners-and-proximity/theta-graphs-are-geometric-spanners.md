# Θ-graphs are geometric spanners

Joining each point to a nearest neighbour, measured by projection onto the cone bisector, in each of k equal cones around it gives a sparse graph that approximates all Euclidean distances within a constant factor when k is at least nine.

**Theorem (Keil and Gutwin, 1992).** Let $k \ge 9$ be an integer and $\theta = 2\pi/k$, so $\theta < \pi/4$. Fix rays $\rho_0, \dots, \rho_{k-1}$ from the origin in directions $2\pi j/k$, and let $C_j$ be the half-open cone of directions from $\rho_j$ (included) counterclockwise to $\rho_{j+1}$ (excluded), indices mod $k$, so that every nonzero vector lies in exactly one cone. For a finite set $P \subset \mathbb{R}^2$ and $p \in P$, for each $j$ with $(p + C_j) \cap (P \setminus \{p\}) \ne \emptyset$ join $p$ to a point $q$ of this set minimizing the length of the orthogonal projection of $q - p$ onto the bisector of $C_j$, ties broken by any fixed rule. The resulting (undirected) *$\Theta$-graph* has at most $k|P|$ edges, and for all $u, v \in P$ it contains a $u$–$v$ path of length at most

$$
\frac{1}{\cos\theta - \sin\theta}\, \|u - v\|.
$$

## Expansion

Induction on the rank of $\|u - v\|$ among the pairwise distances. Let $w$ be the neighbour chosen by $u$ in the cone $C_j$ containing $v - u$ (so $w = v$ is possible). Both $w - u$ and $v - u$ lie in the closed cone of angle $\theta$, and the projection of $w - u$ on its bisector is at most that of $v - u$; an elementary computation in the triangle $uvw$ gives $\|w - v\| \le \|u - v\| - (\cos\theta - \sin\theta)\|u - w\|$, valid for any choice among tied minimizers. As $\theta < \pi/4$ this gives $\|w - v\| < \|u - v\|$ when $w \ne v$, and the induction hypothesis for $(w, v)$ gives a path of length at most $\|u - w\| + t\|w - v\| \le t\|u - v\|$ with $t = 1/(\cos\theta - \sin\theta)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Geometric t-spanners
- Half-open cone partitions and projection distances
- The triangle inequality $\|w - v\| \le \|u - v\| - (\cos\theta - \sin\theta)\|u - w\|$ for points of a cone of angle $\theta < \pi/4$
- Induction on the order of pairwise distances

## Depends on

- [Geometric spanner](../geometric-spanner.md)

## Proof depends on

- [Geometric spanner](../geometric-spanner.md)

## Sources

- J. M. Keil and C. A. Gutwin, "Classes of graphs which approximate the complete Euclidean graph", *Discrete & Computational Geometry* 7 (1992), 13–28, [https://doi.org/10.1007/bf02187821](https://doi.org/10.1007/bf02187821) (main theorem on Θ-graphs).
