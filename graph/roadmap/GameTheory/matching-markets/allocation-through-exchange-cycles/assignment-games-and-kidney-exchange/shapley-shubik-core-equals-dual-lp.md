# Assignment game core equals dual LP solutions

The core of the assignment game is nonempty and coincides with the set of optimal solutions of the dual of the optimal assignment linear program.

**Setting.** An assignment game with buyers $B$, sellers $S$ and surpluses $a_{ij}\ge0$. The optimal assignment linear program is

$$
\max\sum_{i\in B}\sum_{j\in S}a_{ij}x_{ij}\quad\text{s.t.}\quad\sum_{j\in S}x_{ij}\le1,\ \sum_{i\in B}x_{ij}\le1,\ x_{ij}\ge0,
$$

with dual: minimize $\sum_iu_i+\sum_jv_j$ subject to $u_i+v_j\ge a_{ij}$, $u_i\ge0$, $v_j\ge0$.

**Theorem (Shapley and Shubik 1971).** The primal program has an integral optimal solution, its value is $w(B\cup S)$, and the core equals the set of optimal dual solutions $(u,v)$. In particular the core is a nonempty compact convex polytope.

## Depends on

- [Assignment game](assignment-game-model.md)

## Proof depends on

None.

## Sources

- [Shapley and Shubik, The assignment game I: The core, International Journal of Game Theory 1 (1971), 111-130](https://doi.org/10.1007/bf01753437)
