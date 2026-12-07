# Hong–Kung S-partition I/O lower bound theorem

Every complete red–blue pebbling of a computation DAG with $S$ red pebbles induces a valid $2S$-partition whose number of parts is bounded by the I/O count, yielding the universal lower bound $Q(G, S) \ge S\,(P(2S) - 1)$.

Let $G = (V, E)$ be a finite computation DAG in which every vertex lies on a directed path to some output vertex, let $S \ge \max_{v \in V} \deg^-(v) + 1$ be the fast-memory size, let $Q(G, S)$ be the minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md), and let $P(2S)$ be the minimum number of subsets in any [$2S$-partition](s-partition-of-a-computation-dag.md) of $G$.

**Theorem (Hong–Kung Theorem 3.1 and Lemma 3.1).**

1. Any complete calculation of $G$ with $S$ red pebbles and $Q$ I/O operations can be partitioned into $h = \lceil Q / S \rceil$ (or $1$ if $Q = 0$) subcalculations, inducing a valid $2S$-partition $\{V_1, \dots, V_h\}$ of $G$ in which each of the first $h - 1$ subcalculations performs exactly $S$ I/O transitions (rules R1 or R2) and the last performs at most $S$.
2. Consequently,

$$
Q(G, S) \ge S \cdot \bigl(P(2S) - 1\bigr) \ge S \cdot \bigl(P_D(2S) - 1\bigr).
$$

## Proof sketch

Divide an optimal complete calculation $C$ of cost $Q$ into $h$ contiguous subcalculations $C_1, \dots, C_h$ such that $C_1, \dots, C_{h-1}$ each contain exactly $S$ I/O moves (rules R1 or R2) and $C_h$ contains at most $S$ I/O moves; hence $Q \ge S(h - 1)$. For $i = 1, \dots, h$, define $V_i$ as the largest set of vertices not already placed in $\bigcup_{j < i} V_j$ that receive a red pebble via R1 or R3 during $C_i$ and, at the end of $C_i$, hold a red pebble, hold a blue pebble placed during $C_i$, or have a child in $V_i$. Backward induction from the outputs (all blue-pebbled at the end of $C_h$) shows $\bigcup_i V_i = V$ (P1) and every edge between distinct parts runs from $V_j$ to $V_i$ with $j < i$ (P4). For P2, the vertices holding red pebbles just before $C_i$ (at most $S$) together with vertices read by R1 during $C_i$ (at most $S$) form a dominator set of $V_i$ of size at most $2S$. For P3, every vertex in the minimum set $M(V_i)$ holds either a red pebble at the end of $C_i$ (at most $S$) or a blue pebble written by R2 during $C_i$ (at most $S$), so $|M(V_i)| \le 2S$. Thus $h \ge P(2S)$, giving $Q \ge S(P(2S) - 1)$.

## Depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Proof depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 3, Theorem 3.1 and Lemma 3.1.
