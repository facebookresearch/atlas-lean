# Dijkstra's algorithm with a binary heap computes shortest-path distances in O((m + n) log n) time

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md), with $c(e) \ge 0$ for every edge $e$, $n = |V|$ and $m = |E|$. Run that algorithm with an addressable priority queue, such as a binary min-heap, whose $\mathrm{insert}$, $\mathrm{deleteMin}$ and $\mathrm{decreaseKey}$ take time $O(\log n)$ on a queue of at most $n$ nodes: there are constants $a$ and $n_1$ such that each call of these operations takes time at most $a \log_2 n$ whenever $n \ge n_1$. Then every run stops with $d[v] = \mu(s, v)$ for every node $v$ (the [shortest-path distance](shortest-path-distance.md)), and takes time $O((m + n) \log n)$: there are constants $C$ and $n_0$ such that every run on an input with $n \ge n_0$ nodes takes time at most $C (m + n) \log_2 n$. Time is counted in the RAM model, which charges one unit per machine instruction.

The page assumes, as [Queue operations and running time of Dijkstra's algorithm with an addressable priority queue](priority-queue-operation-counts.md) does, that setting up the initial tentative distances, the parent pointers and the queue holding $s$ takes time $O(n)$, that a test whether $v \in Q$ takes constant time, and that the edges out of a node can be listed in time proportional to one plus their number. The page also assumes, as that page does, that each edge cost, each tentative distance, each sum $d[u] + c(e)$ that the algorithm forms and $+\infty$ fits in one memory cell, and that each such addition, and each comparison of two of these values, takes constant time.

## Remarks

The source's claims beyond the statement above. Erickson states the bound in another form: "Thus, if we implement the underlying priority queue using a standard binary heap, which supports each operation in $O(\log V)$ time, Dijkstra runs in $O(E \log V)$ time." (p. 288). Of the RAM model, Mehlhorn and Sanders write: "Our default assumption is that integers bounded by a polynomial in the size of the data being processed can be stored in a single cell." (Sect. 2.2, p. 23), and "We may also assume that there are operations which interpret the bits stored in a register as a floating-point number, i.e., a finite-precision approximation of a real number." (Sect. 2.2, p. 24).

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md)

## Proof depends on

- [Correctness of Dijkstra's algorithm](dijkstra-computes-shortest-path-distances.md)
- [The priority-queue version of Dijkstra's algorithm makes a run of Dijkstra's algorithm](priority-queue-version-runs-dijkstra.md)
- [Queue operations and running time of Dijkstra's algorithm with an addressable priority queue](priority-queue-operation-counts.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, Theorem 10.5, p. 196, with its proof, pp. 197–198, the implementation with a priority queue, Fig. 10.6, p. 198, and its running time, pp. 198–199, with a binary heap $O((m + n) \log n)$ (p. 199); Sect. 2.1, p. 21, and Sect. 2.2, pp. 23–25 (the $O$ notation and the RAM model).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, Fig. 8.11, p. 285, Theorem 8.5, p. 287 (the correctness part), and p. 288 (a standard binary heap supports each of the three operations in $O(\log V)$ time, and the bound).
- E. Demaine, J. Ku and J. Solomon, *Lecture 13: Dijkstra's Algorithm*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 2 (a changeable priority queue built from a priority queue cross-linked with a direct access array on the vertex ids) and p. 4 (with a binary heap, decrease-key in $O(\log n)$ time and deletion of a minimum in $O(\log n)$ amortized time).
