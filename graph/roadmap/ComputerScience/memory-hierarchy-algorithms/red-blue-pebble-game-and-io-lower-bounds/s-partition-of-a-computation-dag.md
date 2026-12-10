# S-partition, dominator set, and minimum set of a computation DAG

An $S$-partition decomposes a computation DAG into blocks whose quotient dependence graph is acyclic and each of which has a dominator set and minimum set of size at most $S$, capturing the combinatorial bottleneck of limited fast memory.

Let $G = (V, E)$ be a finite DAG with input vertices $I \subseteq V$, and let $S \ge 1$ be an integer. For any subset $U \subseteq V$:

- A *dominator set* for $U$ is a set $D \subseteq V$ such that every directed path from an input vertex in $I$ to any vertex in $U$ contains at least one vertex of $D$.
- The *minimum set* $M(U) \subseteq U$ is the set of sinks of the induced subgraph $G[U]$, i.e., vertices $v \in U$ with no edge $(v, w) \in E$ into $U$.

A family $\{V_1, V_2, \dots, V_h\}$ of subsets of $V$ is an *$S$-partition* of $G$ if it satisfies four properties:

- **P1 (Partition):** $V_1, \dots, V_h$ are pairwise disjoint and $\bigcup_{i=1}^h V_i = V$.
- **P2 (Bounded dominator set):** Every $V_i$ has a dominator set $D_i \subseteq V$ with $|D_i| \le S$.
- **P3 (Bounded minimum set):** Every $V_i$ has minimum set satisfying $|M(V_i)| \le S$.
- **P4 (No cyclic dependence):** The quotient relation $V_i \prec V_j$ (meaning some edge $(u, v) \in E$ has $u \in V_i$ and $v \in V_j$ with $i \ne j$) is acyclic.

An *$S$-dominator partition* satisfies P1, P2, and P4 (dropping P3). Define $P(S)$ to be the minimum cardinality $h$ of any $S$-partition of $G$, and $P_D(S)$ the minimum cardinality of any $S$-dominator partition; clearly $P_D(S) \le P(S)$.

## Depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [Computation DAG](../../parallel-algorithms/work-span-model-and-brent-s-theorem/dag.md)

## Proof depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 3 (Properties P1–P4) and Section 4.
