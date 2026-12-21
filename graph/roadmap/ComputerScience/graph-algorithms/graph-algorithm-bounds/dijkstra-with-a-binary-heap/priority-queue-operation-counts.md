# Queue operations and running time of Dijkstra's algorithm with an addressable priority queue

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md), with $c(e) \ge 0$ for every edge $e$, $n = |V|$ and $m = |E|$. In every run of that algorithm, each node is inserted into the queue at most once and returned by $\mathrm{deleteMin}$ at most once, and each edge is treated at most once, so the run makes at most $n$ calls of $\mathrm{insert}$, at most $n$ calls of $\mathrm{deleteMin}$ and at most $m$ calls of $\mathrm{decreaseKey}$. Hence, if $T_{\mathrm{ins}}(n), T_{\mathrm{del}}(n), T_{\mathrm{dec}}(n) \ge 1$ bound the time of one call of $\mathrm{insert}$, $\mathrm{deleteMin}$ and $\mathrm{decreaseKey}$ on a queue of at most $n$ nodes, the run takes time

$$
O\big(m \cdot T_{\mathrm{dec}}(n) + n \cdot (T_{\mathrm{del}}(n) + T_{\mathrm{ins}}(n))\big),
$$

that is, at most a constant times this quantity, where the constant does not depend on the input but may depend on the queue and on the constants in the assumptions below. Time is counted in the RAM model, which charges one unit per machine instruction.

The page assumes that setting up the initial tentative distances, the parent pointers and the queue holding $s$ takes time $O(n)$, that a test whether $v \in Q$ takes constant time, and that the edges out of a node can be listed in time proportional to one plus their number. The page also assumes that each edge cost, each tentative distance, each sum $d[u] + c(e)$ that the algorithm forms and $+\infty$ fits in one memory cell, and that each such addition, and each comparison of two of these values, takes constant time.

## Remarks

The source's claims beyond the statement above. Mehlhorn and Sanders bound by $O(n)$ the time to give the arrays $d$ and $\mathrm{parent}$ their initial values and to create the queue $Q = \{s\}$ (Sect. 10.3, p. 198). Of the RAM model, they assume by default that one memory cell can hold any integer bounded by a polynomial in the input size (Sect. 2.2, p. 23), and they also allow instructions that treat a register's bit pattern as a floating-point value, that is, a real number held to finite precision (Sect. 2.2, p. 24).

## Depends on

- [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md)

## Proof depends on

- [The priority-queue version of Dijkstra's algorithm makes a run of Dijkstra's algorithm](priority-queue-version-runs-dijkstra.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, pp. 198–199 (the counts of queue operations and the total execution time $T_{\mathrm{Dijkstra}}$), Sect. 2.2, pp. 23–25 (the RAM model, one time step per instruction), and Sect. 2.1, p. 21 (the $O$ notation).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, for the same algorithm: by Lemma 8.4 no vertex is scanned twice, so no edge is relaxed twice (p. 287), and the algorithm makes at most $E$ calls of DecreaseKey and at most $V$ calls each of Insert and ExtractMin (p. 288).
