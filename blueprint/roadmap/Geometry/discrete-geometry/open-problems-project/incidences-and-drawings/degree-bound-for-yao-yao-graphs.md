# Yao–Yao graphs have degree at most twice the cone count

For every $k\ge1$ and every finite set $P$ of distinct planar sites, the degree of each vertex in the undirected graph $YY_k(P)$ is at most $2k$. This bound does not depend on which consistent choices resolve distance ties.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](incoming-pruning-in-a-yao-yao-graph.md).
- Vertex degree in a simple undirected graph.

## Proof depends on

Before orientations are forgotten, each site has at most $k$ outgoing arcs because there was at most one choice in each of its own sectors and pruning only removes arcs. It has at most $k$ retained incoming arcs because the second pass keeps at most one per sector at that site. Each undirected neighbor accounts for at least one incoming or outgoing arc, and an opposite pair only contributes one neighbor. Hence the degree is at most $k+k$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §1, immediately after the reverse Yao step.
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, immediately after Definition 3.
