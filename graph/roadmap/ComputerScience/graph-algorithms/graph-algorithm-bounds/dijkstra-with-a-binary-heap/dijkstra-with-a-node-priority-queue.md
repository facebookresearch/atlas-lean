# Dijkstra's algorithm with an addressable priority queue

Let $G = (V, E)$, $c$ and $s$ be as on [Tentative distances and edge relaxation](edge-relaxation.md), with $c(e) \ge 0$ for every edge $e$. An *addressable priority queue on the nodes* holds a set $Q \subseteq V$ of nodes, each with a real key, and supports four operations: a test whether $v \in Q$; $\mathrm{insert}(v)$ for $v \notin Q$, which adds $v$ with a given key; $\mathrm{decreaseKey}(v)$ for $v \in Q$, which lowers the key of $v$ to a given value; and, for $Q \ne \emptyset$, $\mathrm{deleteMin}$, which removes from $Q$ and returns a node whose key is minimal in $Q$. *Dijkstra's algorithm with an addressable priority queue* starts from the initial tentative distances and parent pointers of that page and an empty queue, and inserts $s$ with key $d[s] = 0$. While $Q \ne \emptyset$, it calls $\mathrm{deleteMin}$, which returns a node $u$, and then treats every edge $e = (u, v) \in E$ out of $u$, in any order: if $d[u] + c(e) < d[v]$, it sets $d[v] := d[u] + c(e)$ and $\mathrm{parent}[v] := u$, and then calls $\mathrm{decreaseKey}(v)$ with key $d[v]$ if $v \in Q$, and $\mathrm{insert}(v)$ with key $d[v]$ otherwise. It stops when $Q = \emptyset$. A *run* of the algorithm is any such execution, for any node of minimal key that $\mathrm{deleteMin}$ returns and any order of the edges out of each node.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Tentative distances and edge relaxation](edge-relaxation.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, p. 198 (the implementation with a priority queue of nodes whose decreaseKey addresses items by node, Fig. 10.6), and Chap. 6, pp. 127–128 (the operations of priority queues and of addressable priority queues).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, Fig. 8.11, p. 285: the same algorithm, which inserts a vertex when it is first relaxed and decreases its key afterwards.
