# Dijkstra's algorithm with a binary heap

On a directed graph with nonnegative edge costs, Dijkstra's algorithm computes the shortest-path distances from a source node by scanning nodes in order of their tentative distances. With the nodes still to be scanned kept in an addressable binary heap, it runs in $O((m + n) \log n)$ time on a graph with $n$ nodes and $m$ edges.

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Tentative distances and edge relaxation](edge-relaxation.md)
- [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md)
- [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md)
- [Shortest paths exist when edge costs are nonnegative](shortest-paths-exist-for-nonnegative-costs.md)
- [Subpaths of shortest paths are shortest paths](subpaths-of-shortest-paths.md)
- [Shortest-path distances do not decrease along a shortest path](distances-do-not-decrease-along-shortest-paths.md)
- [Finite tentative distances are path costs](tentative-distances-are-path-costs.md)
- [Dijkstra's algorithm scans every reachable node](dijkstra-scans-every-reachable-node.md)
- [A node's tentative distance is its distance when Dijkstra's algorithm scans it](scanned-node-has-its-distance.md)
- [Correctness of Dijkstra's algorithm](dijkstra-computes-shortest-path-distances.md)
- [The priority-queue version of Dijkstra's algorithm makes a run of Dijkstra's algorithm](priority-queue-version-runs-dijkstra.md)
- [Queue operations and running time of Dijkstra's algorithm with an addressable priority queue](priority-queue-operation-counts.md)
- [Dijkstra's algorithm with a binary heap computes shortest-path distances in O((m + n) log n) time](binary-heap-dijkstra-correctness-and-time.md)

The dense implementation, which scans every node to select a minimum, is in [Dijkstra's algorithm](../../shortest-paths/dijkstra-s-algorithm/README.md), and the operation counts of the version that inserts every node into the queue first are in [Dijkstra's Algorithm and Priority-Queue Costs](../../shortest-paths/dijkstra-priority-queue-costs/README.md).

## Sources

K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008, Sect. 10.1 and 10.3, pp. 191–199; J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.1, 8.2 and 8.6, pp. 274–288; E. Demaine, J. Ku and J. Solomon, lecture notes 11 and 13 of 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020; E. W. Dijkstra, "A note on two problems in connexion with graphs", *Numerische Mathematik* 1 (1959), pp. 269–271; T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 4th ed., MIT Press, 2022.
