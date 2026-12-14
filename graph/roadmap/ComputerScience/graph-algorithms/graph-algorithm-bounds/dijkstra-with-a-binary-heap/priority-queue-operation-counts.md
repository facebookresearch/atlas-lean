# Queue operations and running time of Dijkstra's algorithm with an addressable priority queue

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md), with $c(e) \ge 0$ for every edge $e$, $n = |V|$ and $m = |E|$. In every run of that algorithm, each node is inserted into the queue at most once and returned by $\mathrm{deleteMin}$ at most once, and each edge is treated at most once, so the run makes at most $n$ calls of $\mathrm{insert}$, at most $n$ calls of $\mathrm{deleteMin}$ and at most $m$ calls of $\mathrm{decreaseKey}$. Hence, if $T_{\mathrm{ins}}(n), T_{\mathrm{del}}(n), T_{\mathrm{dec}}(n) \ge 1$ bound the time of one call of $\mathrm{insert}$, $\mathrm{deleteMin}$ and $\mathrm{decreaseKey}$ on a queue of at most $n$ nodes, the run takes time

$$
O\big(m \cdot T_{\mathrm{dec}}(n) + n \cdot (T_{\mathrm{del}}(n) + T_{\mathrm{ins}}(n))\big),
$$

that is, at most a constant times this quantity, the constant depending neither on the input nor on the queue. Time is counted in the RAM model, which charges one unit per machine instruction.

The page assumes that setting up the initial tentative distances, the parent pointers and the queue holding $s$ takes time $O(n)$, that a test whether $v \in Q$ takes constant time, and that the edges out of a node can be listed in time proportional to one plus their number.

## Remarks

The source's analysis (pp. 198–199) charges time $O(n)$ for initializing $d$ and $\mathrm{parent}$ and setting up the queue holding $s$ (p. 198), addresses the queue by nodes through a node array and lists the edges out of each scanned node, but states the cost neither of a test whether $v \in Q$ nor of listing the edges. The page adds the three assumptions, the first for any queue that the algorithm is run with.

## Depends on

- [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md)

## Proof depends on

- [The priority-queue version of Dijkstra's algorithm makes a run of Dijkstra's algorithm](priority-queue-version-runs-dijkstra.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, pp. 198–199 (the counts of queue operations and the total execution time $T_{\mathrm{Dijkstra}}$), Sect. 2.2, pp. 23–25 (the RAM model, one time step per instruction), and Sect. 2.1, p. 21 (the $O$ notation).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, for the same algorithm: "Lemma 8.4 immediately implies that each vertex is scanned at most once, and thus that each edge is relaxed at most once." (p. 287), and "Altogether Dijkstra performs at most $E$ DecreaseKey operations, and at most $V$ Insert and ExtractMin operations." (p. 288).
