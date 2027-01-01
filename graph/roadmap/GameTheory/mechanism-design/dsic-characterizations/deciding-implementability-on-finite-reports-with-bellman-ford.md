# Deciding implementability on finitely many reports with Bellman–Ford

Let the social choice rule $f$ be as for [weak and cyclic monotonicity](weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md), with real-valued valuations, and call $f$ implementable when some payments make it dominant-strategy incentive compatible under quasilinear utility. Fix an agent $i$ and a full report profile $b$, using only the other agents’ reports $b_{-i}$ in the gain calculation, and list agent $i$'s admissible valuations completely and without repetition as $v_0, \dots, v_{m-1}$. For reports $j, k < m$ let

$$g_{jk} = v_k(f(v_k, b_{-i})) - v_k(f(v_j, b_{-i}))$$

be the gain. Suppose that $m \ge 1$ and that $D$ is a positive integer such that every $\ell_{jk} = D g_{jk}$ is an integer. Let $E$ be a list containing each of the following integer-weighted directed edges on the vertices $0, \dots, m$ exactly once, in any order: for every ordered pair $j \ne k$ of reports an edge from $j$ to $k$ of weight $\ell_{jk}$, and for every report $j$ an edge from the added source $m$ to $j$ of weight $0$. Run the [Bellman–Ford algorithm](../../../ComputerScience/graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md) on $E$ from $m$. Then no edge of $E$ enters $m$, and:

1. It returns distances if and only if $\sum_{t < n} \ell_{c_t c_{t+1}} \ge 0$ for every $n \ge 0$ and every sequence $c_0, \dots, c_n$ of report indices with $c_n = c_0$, repetitions allowed. In that case each distance $d(j)$, $j < m$, is a finite integer with $d(j) \le 0$, $d(k) \le d(j) + \ell_{jk}$ for all $j, k < m$, and for every real constant $C$ the payments $p(v_j) = d(j)/D + C$ make truthful reporting optimal: an agent $i$ whose true valuation is $v_k$ does at least as well by reporting $v_k$ and paying $p(v_k)$ as by reporting any $v_j$ and paying $p(v_j)$.
2. It returns a reachable negative cycle witness if and only if some such closed sequence has $\sum_{t < n} \ell_{c_t c_{t+1}} < 0$. In that case every edge of the witness's cycle joins two reports, and for some $n > 0$ and some closed sequence $c_0, \dots, c_n = c_0$ of report indices whose first index is the witness's base vertex, the cycle is the list of the edges from $c_t$ to $c_{t+1}$ of weight $\ell_{c_t c_{t+1}}$, $t < n$, and $\sum_{t < n} \ell_{c_t c_{t+1}} < 0$. Then no payments for agent $i$ at $b_{-i}$ make truthful reporting optimal, and $f$ is not implementable.

The full profile already gives a report $b_i$, so $m>0$ without a separate lower bound. If every gain $g_{jk}$ is rational, then some positive integer $D$ makes every $D g_{jk}$ an integer, and along every finite sequence $c_0, \dots, c_n$ of report indices, closed or not, $\sum_{t < n} D g_{c_t c_{t+1}}$ is nonnegative, or negative, exactly when $\sum_{t < n} g_{c_t c_{t+1}}$ is.

Finally, list the agents and the full report profiles completely and without repetition, list each agent's admissible valuations completely and without repetition (possibly none), and for each agent $i$ and profile $b$ take a positive integer $D_{i,b}$ that makes the scaled gains of that slice integers and an edge list as above. Then Bellman–Ford returns distances on every slice if and only if $f$ is [cyclically monotone](is-cyclically-monotone.md), and if and only if $f$ is implementable. When it does, every report distance is finite, and charging agent $i$ at profile $b$ the distance of $b_i$ divided by $D_{i,b}$ makes $f$ dominant-strategy incentive compatible.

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
