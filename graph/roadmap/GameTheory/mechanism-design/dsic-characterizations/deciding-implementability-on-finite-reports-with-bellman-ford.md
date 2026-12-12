# Deciding implementability on finitely many reports with Bellman–Ford

Let the social choice rule $f$ and the gains be as for [weak and cyclic monotonicity](weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md). Fix an agent $i$ and reports $b_{-i}$ of the other agents, and suppose that agent $i$ has finitely many admissible valuations $V_i = \{v_0, \dots, v_{m-1}\}$, $m \ge 1$, listed without repetition, and that every gain

$$\ell_{jk} = v_k(f(v_k, b_{-i})) - v_k(f(v_j, b_{-i})), \qquad j, k < m,$$

is an integer, as when every valuation takes integer values. Let $E$ be a list, in any order, of the following integer-weighted directed edges on the vertices $0, \dots, m$: for every ordered pair $j \ne k$ of reports an edge from $j$ to $k$ of weight $\ell_{jk}$, and for every report $j$ an edge from the added source $m$ to $j$ of weight $0$. Run the [Bellman–Ford algorithm](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md) on $E$ from $m$. Then:

1. It returns distances if and only if $f$ is cyclically monotone for agent $i$ at $b_{-i}$, that is, $\sum_{t < n} \ell_{c_t c_{t+1}} \ge 0$ for every closed sequence $c_0, \dots, c_n = c_0$ of indices of reports. In that case each distance $d(j)$, $j < m$, is an integer with $d(j) \le 0$, and $d(k) \le d(j) + \ell_{jk}$ for all $j, k < m$: with the payments $p_i(v_j, b_{-i}) = d(j)$, an agent $i$ whose true valuation is $v_k$ does at least as well by reporting $v_k$ as by reporting any $v_j$.
2. Otherwise it returns a reachable negative cycle witness. No edge enters $m$, so its cycle runs through reports only and is a closed sequence of reports of negative total gain. Then no payments for agent $i$ at $b_{-i}$ make $f$ incentive compatible there, and $f$ is not implementable.

The payments in 1 are signed and are not normalized: neither individual rationality nor any revenue target is part of the guarantee, and adding one constant to all of them gives payments that also work. When the gains are rational, multiplying all of them by a common positive denominator $D$ gives integer gains whose cycle sums have the same signs, and the distances divided by $D$ are payments. The graph has one vertex for each report of agent $i$, not one for each alternative, and $m$ is the number of reports. If there are finitely many agents, every report set is finite, and every slice has integer (or rational) gains, running the test for every agent and every profile of the others' reports decides whether $f$ is implementable and, when it is, gives implementing payments.

## Proof sketch

With $q(v_j) = p_i(v_j, b_{-i})$, incentive compatibility at this slice is the system of difference constraints $q(v_k) - q(v_j) \le \ell_{jk}$, and $E$ is its constraint graph with an added source joined to every vertex by an edge of weight $0$. Every vertex is reachable from $m$ and no cycle passes through $m$, so a negative cycle is reachable exactly when some cycle of reports has negative total gain; a closed sequence of reports with negative total gain splits at repeated reports into cycles, one of which is negative. If Bellman–Ford returns distances, reachability first gives a finite integer $d(j)$ at every report. For $j = k$ the constraint is immediate because $\ell_{jj}=0$. For $j \ne k$, $d(j)$ is realized by a walk from $m$; extending that walk by the edge from $j$ to $k$ and using that distances are lower bounds on walk weights gives $d(k) \le d(j) + \ell_{jk}$, and the edge from $m$ gives $d(j) \le 0$. If it returns a witness, summing the incentive constraints along its cycle gives a contradiction, as in the necessity part of Rochet's theorem.

## Examples

- *Implementable.* Two alternatives $x, y$, reports $v_0 = (0, 1)$, $v_1 = (0, 3)$, $v_2 = (0, 4)$ (values at $x$ and $y$), and $f(v_0) = x$, $f(v_1) = f(v_2) = y$. The gains are $\ell_{01} = 3$, $\ell_{02} = 4$, $\ell_{10} = \ell_{20} = -1$ and $\ell_{12} = \ell_{21} = 0$. Bellman–Ford returns the distances $d = (-1, 0, 0)$ for the reports. With the payments $(-1, 0, 0)$, true valuation $v_k$ reporting $v_0, v_1, v_2$ gets utilities $(1, 1, 1)$ for $k = 0$, $(1, 3, 3)$ for $k = 1$ and $(1, 4, 4)$ for $k = 2$, so truthful reporting is optimal; adding $1$ to every payment gives the posted price $1$ for $y$.
- *Not implementable.* Three alternatives $0, 1, 2$, reports $v_0 = (2, 0, 3)$, $v_1 = (3, 2, 0)$, $v_2 = (0, 3, 2)$ (values at $0, 1, 2$), and $f(v_t) = t$. Every closed sequence of two steps through two distinct reports has gain $1$, so $f$ is weakly monotone, but $\ell_{01} + \ell_{12} + \ell_{20} = (2 - 3) + (2 - 3) + (2 - 3) = -3$, and Bellman–Ford returns a negative cycle witness whose cycle is $0 \to 1 \to 2 \to 0$ up to rotation, the only simple negative cycle, up to rotation. No payments implement $f$.

## Expansion

Statement prerequisites:

- [Cyclic monotonicity of a social choice rule](is-cyclically-monotone.md)
- [Dominant-strategy incentive compatibility on the admissible reports](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)
- [Quasilinear utility](../the-taxation-principle/quasilinear-utility.md)
- [Bellman–Ford algorithm](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md)
- [Bellman-Ford distance table](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/distances.md)
- [Reachable negative cycle witness](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/reachable-negative-cycle.md)

Proof prerequisites:

- [Rochet's characterization of implementability](implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md)
- [Bellman-Ford succeeds exactly when no negative cycle is reachable](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford-returns-distances-iff.md)
- [Bellman-Ford reports a negative cycle exactly when one is reachable](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford-returns-negative-cycle-iff.md)
- [Only unreachable vertices remain at infinite distance](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford-distance-eq-none-iff.md)
- [Bellman-Ford distances are realized by walks](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford-distance-realized.md)
- [Bellman-Ford distances are lower bounds on walk weights](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford-distance-minimal.md)

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §24.4, Theorem 24.9: a system of difference constraints has the shortest-path distances from the added vertex as a solution when its constraint graph has no negative-weight cycle, and no solution when it has one.
- I. Ashlagi, M. Braverman, A. Hassidim and D. Monderer, "Monotonicity and implementability", *Econometrica* 78(5) (2010), 1749–1772, §2, p. 1752, (1) and Theorem 1.
- J.-C. Rochet, "A necessary and sufficient condition for rationalizability in a quasi-linear context", *Journal of Mathematical Economics* 16(2) (1987), 191–200.
