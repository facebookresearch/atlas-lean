# Nemhauser–Trotter and crown decomposition $2k$-vertex kernel for Vertex Cover

Using the Nemhauser–Trotter half-integral linear-programming relaxation (or crown decompositions for $3k$), $k$-Vertex Cover admits a polynomial-time kernel with at most $2k$ vertices, improving Buss's quadratic $O(k^2)$ kernel.

## Statement

$k$-Vertex Cover admits a kernel with at most $2k$ vertices: there is a polynomial-time algorithm that, given a finite simple graph $G = (V, E)$ and an integer $k \ge 0$, either correctly reports that $(G, k)$ is a no-instance or returns an equivalent instance $(G', k')$ with $|V(G')| \le 2k$ (Cygan et al., Theorem 2.21).

## Expansion

When the reduction does not reject, the returned instance is $(G[V_{1/2}], k - |V_1|)$, so $k' \le k$ and $|V(G')| \le 2k'$; a no-instance with small $k$ cannot in general be replaced by an equivalent instance meeting that tighter bound, which is why the statement allows the algorithm to report a no-instance.

## Proof

Solve the Vertex Cover linear program $\min \sum_{v \in V} x_v$ subject to $x_u + x_v \ge 1$ for all $\{u, v\} \in E$ and $x_v \ge 0$. By Nemhauser–Trotter's theorem (proved via a minimum vertex cover in the bipartite double cover of $G$), there is a polynomial-time computable optimal solution $x^* \in \{0, 1/2, 1\}^V$. Let $V_0, V_{1/2}, V_1$ partition $V$ by $x^*$-value. By Nemhauser–Trotter persistence, there exists a minimum vertex cover $S$ of $G$ containing $V_1$ and disjoint from $V_0$. Deleting $V_0 \cup V_1$ and setting $k' = k - |V_1|$ leaves the induced subgraph $G' = G[V_{1/2}]$. Because $x^* = 1/2$ on $V_{1/2}$ is optimal, the LP optimum of $G'$ is $|V_{1/2}| / 2$; if $|V_{1/2}| > 2 k'$, then every integer vertex cover of $G'$ has size at least $|V_{1/2}| / 2 > k'$ and the algorithm rejects immediately, else $|V(G')| \le 2 k'$.

## Depends on

- [Parameterized problems](../../complexity-classes/parameterized-complexity/param-problem.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)
- [Buss's kernel for vertex cover](../../complexity-classes/parameterized-vertex-cover/buss-s-kernel-for-vertex-cover.md)

## Proof depends on

- [Parameterized problems](../../complexity-classes/parameterized-complexity/param-problem.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)
- [Buss's kernel for vertex cover](../../complexity-classes/parameterized-vertex-cover/buss-s-kernel-for-vertex-cover.md)

## Sources

- G. L. Nemhauser and L. E. Trotter, "Vertex packings: structural properties and algorithms", *Mathematical Programming* 8(1):232–248, 1975, [https://doi.org/10.1007/BF01580444](https://doi.org/10.1007/BF01580444).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 2.3 and Section 2.5 (Theorem 2.21), [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
