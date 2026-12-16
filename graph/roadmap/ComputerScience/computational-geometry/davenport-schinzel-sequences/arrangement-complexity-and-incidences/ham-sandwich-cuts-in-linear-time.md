# Lo–Matoušek–Steiger linear-time ham-sandwich cut in the plane

Given two disjoint finite point sets in the plane, a line with at most half of each set in each open side can be computed deterministically in linear time.

**Theorem (Lo, Matoušek and Steiger, 1994).** Computation is in the real RAM (exact arithmetic and comparisons of real numbers at unit cost). Let $P_1, P_2 \subset \mathbb{R}^2$ be finite and disjoint, with $n = |P_1| + |P_2| \ge 1$. A *ham-sandwich cut* is a line $\ell$, possibly vertical, such that for $i = 1, 2$ each of the two open half-planes bounded by $\ell$ contains at most $\lfloor |P_i|/2 \rfloor$ points of $P_i$. A ham-sandwich cut always exists, and a deterministic algorithm computes one in $O(n)$ worst-case time.

Points on $\ell$ count for neither side, so no general-position assumption is made. The paper also gives algorithms for $d$ point sets in $\mathbb{R}^d$ with $d \ge 3$, whose running times depend on $d$ and on whether the sets are separated; they are not part of this statement.

## Expansion

*Vertical cuts.* By linear-time selection, compute for each $i$ the closed interval $J_i$ of numbers $c$ such that at most $\lfloor |P_i|/2 \rfloor$ points of $P_i$ have $x$-coordinate less than $c$ and at most $\lfloor |P_i|/2 \rfloor$ greater than $c$ (with $J_i = \mathbb{R}$ if $P_i = \emptyset$). If $J_1 \cap J_2 \ne \emptyset$, output a vertical line $x = c$ with $c$ in it. Otherwise no vertical line is a cut, so by the discrete ham sandwich theorem some non-vertical line is.

*Non-vertical cuts.* Under the duality $p \mapsto p^* : y = p_x x - p_y$, a point lies above a non-vertical line $\ell$ exactly when its dual line lies below the point $\ell^*$. So $\ell$ is a cut exactly when $\ell^*$ lies in $M_1 \cap M_2$, where $M_i$ is the closed set of points having at most $\lfloor |P_i|/2 \rfloor$ lines of $P_i^*$ strictly below and at most $\lfloor |P_i|/2 \rfloor$ strictly above. This set lies between the middle levels of the arrangement of $P_i^*$; when $|P_i|$ is odd it is the median level itself. The algorithm keeps a vertical strip together with an order invariant at its two walls that forces $M_1 \cap M_2$ to meet the strip. Each round shrinks the strip using $\varepsilon$-approximations so that a constant fraction of the lines miss the part of the strip near the relevant levels. Those lines are discarded, and the level indices are adjusted by the number of discarded lines lying above or below. The work decreases geometrically, for $O(n)$ in total.

*Degeneracies.* Run the algorithm on a symbolic perturbation of $P_1 \cup P_2$ and return the limit, as the perturbation parameter tends to $0$, of the computed line. Every cut of a nonempty $P_i$ meets the convex hull of $P_i$, so the limit is a genuine line. It is a cut of the original sets, because a point strictly on one side of the limit line is strictly on that side of all nearby lines, so the counts $\le \lfloor |P_i|/2 \rfloor$ survive in the limit.

Key unstated prerequisites needed before this node is ready for formalization:

- The discrete ham sandwich theorem for two finite sets in the plane
- Point–line duality and levels in line arrangements
- Linear-time selection and prune and search with $\varepsilon$-approximations
- Symbolic perturbation and the closedness of the cut condition under limits of lines

## Depends on

- [Ham sandwich theorem](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/ham-sandwich.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Ham sandwich theorem](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/ham-sandwich.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Sources

- C.-Y. Lo, J. Matoušek and W. Steiger, "Algorithms for ham-sandwich cuts", *Discrete & Computational Geometry* 11 (1994), 433–452, [https://doi.org/10.1007/bf02574017](https://doi.org/10.1007/bf02574017) (planar linear-time algorithm, the main result of the paper for $d = 2$).
