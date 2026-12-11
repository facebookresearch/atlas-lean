# Walk generating functions by total size

Let $T(z)$ be the transfer matrix of a finite sized graph. For a walk $p$ of total size $\sigma(p)$ and weight $w(p)$, record its contribution as $w(p)z^{\sigma(p)}$. For endpoints $i,j$ the resulting formal series is

$$\sum_{p:i\leadsto j}w(p)z^{\sigma(p)}=[(I-T(z))^{-1}]_{ij}.$$

It is rational, with denominator $\det(I-T(z))$ before any cancellation.

## Depends on

- [Transfer matrices of sized graphs](transfer-matrix-of-a-sized-graph.md)

## Proof depends on

- [Powers of a weighted adjacency matrix sum the weights of walks](../../../../../GraphTheory/algebraic-graph-theory/part-01/adj-matrix-pow-weighted-walk-sum.md)
- [Walk length generating functions](walk-length-resolvent.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.6.1, (108) and Proposition V.9, printed p. 357; cofactor argument in §V.5.1, Proposition V.6(i) and proof, printed pp. 337–338](https://ac.cs.princeton.edu/home/AC.pdf).
