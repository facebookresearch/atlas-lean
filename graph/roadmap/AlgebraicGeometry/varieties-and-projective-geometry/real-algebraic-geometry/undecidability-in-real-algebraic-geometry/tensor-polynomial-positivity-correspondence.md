# Tensor entrywise nonnegativity corresponds to polynomial positivity

Let $m\ge1$ and $n\ge0$ be integers, let $T\in(\mathbb R^m)^{\otimes(n+1)}$, and let $p_T$ be its associated polynomial in the disjoint blocks $\mathbf x^{[0]},\ldots,\mathbf x^{[n]}$ of $m$ real variables. The following conditions are equivalent:

1. $T$ is entrywise nonnegative: $T_{j_0,\ldots,j_n}\ge0$ for every $1\le j_0,\ldots,j_n\le m$.
2. $p_T$ is a finite sum of squares of real polynomials in those variables.
3. $p_T$ is globally nonnegative: $p_T(\mathbf a^{[0]},\ldots,\mathbf a^{[n]})\ge0$ for every $(\mathbf a^{[0]},\ldots,\mathbf a^{[n]})\in(\mathbb R^m)^{n+1}$.

The equivalence includes $T=0$ and $n=0$.

## Depends on

- [Polynomial associated with a tensor](tensor-associated-polynomial.md)
- [Finite sums of squares](../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)

## Proof depends on

- [Sums of squares in an ordered semiring are nonnegative](../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/nonnegative.md)
- Section 4.3, p. 31, proof of Lemma 41: nonnegative tensor coordinates give a sum of squares; sums of squares are globally nonnegative; evaluations on standard basis vectors recover tensor coordinates.

## Sources

- G. De las Cuevas, A. Klingler and T. Netzer, "Polynomial decompositions with invariance and positivity inspired by tensors", *Linear Algebra and its Applications* 698 (2024), 537–588, doi:[10.1016/j.laa.2024.05.025](https://doi.org/10.1016/j.laa.2024.05.025); numbering of [arXiv:2109.06680v2](https://arxiv.org/abs/2109.06680v2), Section 4.3, p. 31, Lemma 41.
