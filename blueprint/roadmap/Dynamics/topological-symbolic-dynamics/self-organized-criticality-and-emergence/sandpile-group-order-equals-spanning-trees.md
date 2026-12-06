# Order of the sandpile group equals the number of spanning trees

The number of recurrent configurations of a finite connected graph with a sink is the determinant of its reduced Laplacian, which is its number of spanning trees.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced integer Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Writing $\tau(G)$ for the [number of spanning trees](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/num-spanning-trees.md) of $G$,

$$
\bigl|\mathcal{R}(G, s)\bigr| = \bigl|K(G, s)\bigr| = \det(\Delta_s) = \tau(G).
$$

## Proof idea

By the [isomorphism with the cokernel](sandpile-group-isomorphism-and-kirchhoff-order.md), $|K(G, s)| = |\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}| = |\det \Delta_s|$ by the Smith normal form, and $\det \Delta_s = \tau(G)$ by Kirchhoff's matrix-tree theorem.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)
- [Number of spanning trees](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/num-spanning-trees.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Kirchhoff's matrix-tree theorem](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1018611014097), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Theorem 3.8.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Theorem 2.6.6 and Chapter 3, Theorem 3.1.3.
