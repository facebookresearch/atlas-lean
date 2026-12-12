# Gill-Linusson-Moulton-Steel regular decomposition of the edge-product space

The edge-product space of phylogenetic trees, which records products of edge weights along paths and is the probabilistic analogue of tree space, has a natural decomposition into a regular cell complex whose open cells are indexed by phylogenetic forests.

Let $X$ be a finite set with $n\ge3$ elements. Assign to each edge of a phylogenetic $X$-tree a weight in $[0,1]$ and to each pair $x,y\in X$ the product of the weights along the path from $x$ to $y$; the edge-product space $\mathcal E_n\subseteq[0,1]^{\binom X2}$ is the set of all vectors so obtained, where weight $0$ corresponds to an infinitely long edge and weight $1$ to a contracted edge.

**Theorem (Gill–Linusson–Moulton–Steel, 2008).** Under the hypotheses above, $\mathcal E_n$ is the underlying space of a regular CW complex whose open cells $\sigma_F$ are indexed by phylogenetic $X$-forests $F$, each cell being parametrized by the weights in $(0,1)$ of the edges of $F$:

$$
\mathcal E_n=\bigsqcup_{F}\sigma_F,\qquad \sigma_F\cong(0,1)^{E(F)},\qquad \dim\mathcal E_n=2n-3 .
$$

Under the coordinate change $w_e=e^{-\ell_e}$, the interior points with all weights in $(0,1)$ correspond to tree metrics with positive edge lengths, so $\mathcal E_n$ compactifies tree space.

## Depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)

## Proof depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Edge-product coordinates and their relation to Hadamard/probability models.
2. Cell decomposition indexed by phylogenetic forests.
3. Regularity of the CW complex and contractibility.

## Sources

- [J. Gill, S. Linusson, V. Moulton and M. Steel, *A regular decomposition of the edge-product space of phylogenetic trees*, Advances in Applied Mathematics (2008)](https://doi.org/10.1016/j.aam.2006.07.007)
