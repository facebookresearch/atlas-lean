# Dijkstra's algorithm for nonnegative edge costs

Let $G = (V, E)$, $c$ and $s$ be as on [Tentative distances and edge relaxation](edge-relaxation.md), with $c(e) \ge 0$ for every edge $e$. *Dijkstra's algorithm* starts from the initial tentative distances and parent pointers of that page, with every node unscanned, and repeats the following step while some unscanned node has a finite tentative distance: it chooses an unscanned node $u$ whose tentative distance is minimal among the unscanned nodes, relaxes every edge $(u, v) \in E$ out of $u$, in any order, and declares $u$ scanned. This step *scans* $u$. The algorithm stops when every unscanned node has tentative distance $+\infty$. A *run* of the algorithm is the sequence of steps that it makes from the start until it stops, for any choice among unscanned nodes of equal tentative distance and any order of the edges out of each scanned node.

## Remarks

The source states the algorithm as Fig. 10.4 (p. 197), choosing the unscanned node of minimal tentative distance without saying how ties are broken; the page allows any choice among them, as the source's priority-queue version (Fig. 10.6, p. 198) does through deleteMin, which returns an element of minimal key (Chap. 6, p. 127).

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Tentative distances and edge relaxation](edge-relaxation.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, pp. 196–197 (scanning a node, and the algorithm in Fig. 10.4).
- E. W. Dijkstra, "A note on two problems in connexion with graphs", *Numerische Mathematik* 1 (1959), pp. 269–271: Problem 2, p. 270, the original description of the method, for the minimal path between two given nodes $P$ and $Q$, which constructs the minimal paths from $P$ in order of increasing length until $Q$ is reached.
