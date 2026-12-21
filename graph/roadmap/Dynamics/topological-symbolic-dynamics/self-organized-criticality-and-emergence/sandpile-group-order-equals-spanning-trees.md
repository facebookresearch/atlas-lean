# Order of the sandpile group equals the number of spanning trees

The number of recurrent configurations of a finite connected graph with a sink is the determinant of its reduced Laplacian, which is its number of spanning trees.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced integer Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Writing $\tau(G)$ for the [number of spanning trees](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/num-spanning-trees.md) of $G$,

$$
\bigl|\mathcal{R}(G, s)\bigr| = \bigl|K(G, s)\bigr| = \det(\Delta_s) = \tau(G).
$$

## Proof idea

By the [isomorphism with the cokernel](sandpile-group-isomorphism-and-kirchhoff-order.md), $|K(G, s)| = |\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}| = |\det \Delta_s|$ by the Smith normal form, and $\det \Delta_s = \tau(G)$ by Kirchhoff's matrix-tree theorem.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)
- [Number of spanning trees](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/num-spanning-trees.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Kirchhoff's matrix-tree theorem](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree.md)

## Sources

- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp and D. B. Wilson, ["Chip-firing and rotor-routing on directed graphs"](https://doi.org/10.1007/978-3-7643-8786-0_17), in *In and Out of Equilibrium 2*, Progress in Probability 60, Birkhäuser, 2008, 331–364; numbering and pages of arXiv:0801.3306v4: Lemma 2.8 (p. 6), and the paragraph closing §2 (p. 11), which equates $\det \Delta'$ with the number of spanning trees by the matrix-tree theorem.
