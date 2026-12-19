# Solid grid graphs and their shortest tours

For a finite nonempty set $V \subset \mathbb{Z}^2$ of lattice points, the *grid graph* $G[V]$ has vertex set $V$ and an edge between $u, v \in V$ exactly when $u$ and $v$ are at unit distance, that is, they differ by $1$ in one coordinate and agree in the other. The grid graph $G[V]$ is *solid* when its complement $\mathbb{Z}^2 \setminus V$ is connected in the grid graph of all of $\mathbb{Z}^2$: any two lattice points outside $V$ are joined by a sequence of unit steps that avoids $V$.

Suppose that $G[V]$ is connected, and write $n = |V|$. Distances are measured along the edges of $G[V]$: $d(u, v)$ is the number of edges of a shortest $u$–$v$ path in $G[V]$, which can exceed the ambient distance $|u_1 - v_1| + |u_2 - v_2|$. A *tour* of $G[V]$ is a cyclic order $v_1, \dots, v_n$ of $V$, and its *length* is $\sum_{i=1}^{n} d(v_i, v_{i+1})$ with $v_{n+1} = v_1$; consecutive vertices of a tour need not be adjacent, so a tour corresponds to a closed walk in $G[V]$ that may revisit vertices. A *shortest tour* is a tour of least length.

## Related topics

- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md): a tour of length $n$ uses only edges of $G[V]$.

## Sources

- [The Open Problems Project, problem 54](https://topp.openproblem.net/p54), source file `Problems/P.000054` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("A planar grid graph is a graph whose vertices are any set of points on the planar integer lattice and whose edges connect every pair of vertices at unit distance"; "Distances between nodes correspond to induced shortest-path distances in the graph"; "A grid graph is solid if it does not have any holes, i.e., its complement in the planar integer lattice is connected").
