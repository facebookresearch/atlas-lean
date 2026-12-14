# Tentative distances and edge relaxation

Let $G = (V, E)$ and $c$ be as on [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md), and let $s \in V$ be a source node. *Tentative distances* assign to each node $v$ a value $d[v] \in \mathbb{R} \cup \{+\infty\}$, and *parent pointers* assign to each node $v$ a node $\mathrm{parent}[v]$ or none. Initially $d[s] = 0$ and $\mathrm{parent}[s] = s$, and $d[v] = +\infty$ with no parent for every node $v \ne s$. *Relaxing* an edge $e = (u, v) \in E$ sets $d[v] := d[u] + c(e)$ and $\mathrm{parent}[v] := u$ if $d[u] + c(e) < d[v]$, and changes nothing otherwise. Here $+\infty + x = +\infty$ for every real $x$, and $+\infty < +\infty$ is false, so relaxing an edge out of a node $u$ with $d[u] = +\infty$ changes nothing.

## Remarks

The source states the initial values and the relaxation for tentative distances in $\mathbb{R} \cup \{\infty\}$ (p. 194, and the declaration of $d$ in Fig. 10.6, p. 198) without saying how $+\infty$ is added and compared; the page adds the conventions above.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.1, p. 194 (tentative distances, parent pointers, their initial values and the procedure relax).
