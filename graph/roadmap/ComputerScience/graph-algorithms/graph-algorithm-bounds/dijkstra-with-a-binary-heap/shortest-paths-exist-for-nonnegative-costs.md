# Shortest paths exist when edge costs are nonnegative

Let $G = (V, E)$ and $c$ be as on [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md), with $c(e) \ge 0$ for every edge $e$, and let $s \in V$. Then $G$ has no negative cycle, that is, no path from a node to itself of negative cost, and for every node $v$ reachable from $s$ there is a shortest path from $s$ to $v$.

## Remarks

The source's claims beyond the statement above. Erickson states the general criterion: "To be precise, a shortest path from $s$ to $t$ exists if and only if there is at least one path from $s$ to $t$, but there is no path from $s$ to $t$ that touches a negative cycle." (Sect. 8.2, p. 275).

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 2.9, p. 50 (cycles), Sect. 10.1, pp. 192–193 (negative cycles), and Sect. 10.3, p. 196, opening paragraph (with nonnegative costs there is no negative cycle and shortest paths exist for all nodes reachable from $s$).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.2, p. 275.
