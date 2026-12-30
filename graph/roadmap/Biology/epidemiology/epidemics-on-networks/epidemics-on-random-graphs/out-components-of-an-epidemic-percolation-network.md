# Out-components of an epidemic percolation network

Let $V$ be a finite set and let $\tau_{ij} \in (0, \infty]$ for $i \ne j$ in $V$. The epidemic percolation network of $\tau$ has the set of nodes $V$. For $i \ne j$ it has a directed edge from $i$ to $j$ if $\tau_{ij} < \infty$ and $\tau_{ji} = \infty$, an undirected edge between $i$ and $j$ if $\tau_{ij} < \infty$ and $\tau_{ji} < \infty$, and no edge between them if $\tau_{ij} = \tau_{ji} = \infty$. A path in it follows directed edges in their direction and undirected edges in either direction. The *out-component* of a node $i$ is the set of the nodes that can be reached from $i$ by a path, with $i$ itself.

Let $G_\tau$ be the directed graph on $V$ with an edge $(i, j)$ for all $i \ne j$ with $\tau_{ij} < \infty$. Then the out-component of $i$ in the epidemic percolation network is the set of the nodes that are [reachable](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/shortest-path-distance.md) from $i$ in $G_\tau$. The epidemic percolation network and $G_\tau$ determine each other.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/shortest-path-distance.md), for paths and reachability in a directed graph

## Proof depends on

None.

## Expansion

A good expansion compares single steps: the network allows a step from $i$ to $j$ exactly when $\tau_{ij} < \infty$.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>, in the numbering of arXiv:q-bio/0610057v5, Section 2 (not read; unverified), for the network.

The comparison with $G_\tau$ is derived here.
