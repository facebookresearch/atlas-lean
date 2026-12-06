# The sandpile group does not depend on the sink

The isomorphism class of the sandpile group of a finite connected graph is the same for every choice of sink.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$ and Laplacian $L \in \mathbb{Z}^{V \times V}$, and let $\mathbb{Z}^V_0 = \{x \in \mathbb{Z}^V : \sum_{v} x_v = 0\}$. For every sink $s \in V$, the sandpile group $K(G, s)$ is isomorphic to $\mathbb{Z}^V_0 / L \mathbb{Z}^V$. In particular $K(G, s) \cong K(G, s')$ for all $s, s' \in V$.

## Proof idea

By the [isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md), $K(G, s) \cong \mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$. Deleting the coordinate $s$ maps $\mathbb{Z}^V_0$ isomorphically onto $\mathbb{Z}^{\tilde{V}}$ and $L \mathbb{Z}^V$ onto $\Delta_s \mathbb{Z}^{\tilde{V}}$, since the columns of $L$ sum to zero.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1018611014097), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Theorem 3.8.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Theorem 2.6.6 and Chapter 3, Theorem 3.1.3.
