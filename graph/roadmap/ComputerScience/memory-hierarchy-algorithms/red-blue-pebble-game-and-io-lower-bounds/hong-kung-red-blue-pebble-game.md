# Hong–Kung red–blue pebble game

The Hong–Kung red–blue pebble game models data movement between a fast memory of $S$ words (red pebbles) and an unbounded slow memory (blue pebbles) during the evaluation of a computation directed acyclic graph.

Let $G = (V, E)$ be a finite directed acyclic graph (DAG) with input set $I \subseteq V$ (vertices of in-degree $0$) and output set $O \subseteq V$ (vertices of out-degree $0$), and let $S \ge \max_{v \in V} \deg^-(v) + 1$ be an integer representing the fast-memory capacity (ensuring every vertex can be computed in fast memory). A *configuration* assigns to each vertex $v \in V$ whether it holds a red pebble and/or a blue pebble, subject to the capacity invariant that at most $S$ vertices hold a red pebble simultaneously.

Initially, every input vertex $v \in I$ holds a blue pebble and no other pebbles are on $G$. A *complete calculation* is a finite sequence of legal transitions ending in a configuration where every output vertex $v \in O$ holds a blue pebble, using only the four rules:

- **R1 (Input / Read I/O):** Place a red pebble on any vertex that currently holds a blue pebble (preserving the $\le S$ red-pebble limit).
- **R2 (Output / Write I/O):** Place a blue pebble on any vertex that currently holds a red pebble.
- **R3 (Compute):** Place a red pebble on any vertex $v \notin I$ all of whose immediate predecessors currently hold red pebbles (preserving the $\le S$ red-pebble limit).
- **R4 (Delete):** Remove any red or blue pebble from any vertex.

The *I/O time* (or *I/O cost*) of a calculation is the total number of transitions using rules R1 and R2, and the *minimum I/O complexity* $Q(G, S)$ is the minimum I/O cost over all complete calculations of $G$ with $S$ red pebbles.

## Depends on

- [Computation DAG](../../parallel-algorithms/work-span-model-and-brent-s-theorem/dag.md)

## Proof depends on

- [Computation DAG](../../parallel-algorithms/work-span-model-and-brent-s-theorem/dag.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 2.
