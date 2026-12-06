# Nonnegative inverse of the reduced Laplacian

The reduced Laplacian of a finite connected graph with a sink is symmetric positive definite, and its inverse is entrywise nonnegative with a strictly positive diagonal.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and [reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md) $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Then $\Delta_s$ is symmetric positive definite, hence invertible over $\mathbb{R}$, and its inverse $\Delta_s^{-1}$ is entrywise nonnegative with $(\Delta_s^{-1})_{vv} > 0$ for all $v \in \tilde{V}$.

## Proof idea

$\Delta_s$ is weakly diagonally dominant with positive diagonal and nonpositive off-diagonal entries, strictly dominant at every neighbor of $s$, and every non-sink vertex is joined inside $G - s$ to a neighbor of $s$; so $\Delta_s$ is a symmetric positive-definite nonsingular $M$-matrix, whose inverse is entrywise nonnegative.

## Depends on

- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Proof depends on

- [The grounded weighted Laplacian of an arc network is positive definite](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-pos-def.md)

## Sources

- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Proposition 2.5.2 (termination of chip-firing with a sink).
- R. Cori and D. Rossin, ["On the sandpile group of dual graphs"](https://doi.org/10.1006/eujc.1999.0366), *European Journal of Combinatorics* 21 (2000), no. 4, 447–459, Lemma 1.
