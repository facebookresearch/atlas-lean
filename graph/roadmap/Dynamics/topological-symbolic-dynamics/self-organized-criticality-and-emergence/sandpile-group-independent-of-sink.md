# The sandpile group does not depend on the sink

The isomorphism class of the sandpile group of a finite connected graph is the same for every choice of sink.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$ and Laplacian $L \in \mathbb{Z}^{V \times V}$, and let $\mathbb{Z}^V_0 = \{x \in \mathbb{Z}^V : \sum_{v} x_v = 0\}$. For every sink $s \in V$, the sandpile group $K(G, s)$ is isomorphic to $\mathbb{Z}^V_0 / L \mathbb{Z}^V$. In particular $K(G, s) \cong K(G, s')$ for all $s, s' \in V$.

## Proof idea

By the [isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md), $K(G, s) \cong \mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$. Deleting the coordinate $s$ maps $\mathbb{Z}^V_0$ isomorphically onto $\mathbb{Z}^{\tilde{V}}$ and $L \mathbb{Z}^V$ onto $\Delta_s \mathbb{Z}^{\tilde{V}}$, since the columns of $L$ sum to zero.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)

## Sources

- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp and D. B. Wilson, ["Chip-firing and rotor-routing on directed graphs"](https://doi.org/10.1007/978-3-7643-8786-0_17), in *In and Out of Equilibrium 2*, Progress in Probability 60, Birkhäuser, 2008, 331–364; numbering and pages of arXiv:0801.3306v4: Lemma 4.12 (p. 27), for Eulerian digraphs, with the isomorphism $\mathbb{Z}^n_0 / \mathbb{Z}^n \Delta(G)$ in its proof; an undirected graph, with both orientations of each edge, is Eulerian.
