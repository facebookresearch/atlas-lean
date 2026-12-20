# Generating function of rooted non-plane trees

Let $h_n$ be the number of rooted non-plane trees with $n$ vertices and $H(z)=\sum_{n\ge1}h_nz^n\in\mathbb Q[[z]]$. Then

$$H(z)=z\prod_{m\ge1}(1-z^m)^{-h_m}=z\exp\Big(\sum_{r\ge1}\frac{H(z^r)}{r}\Big),$$

where the infinite product and sum converge coefficient by coefficient and the exponential is formal. For $n\ge1$, the coefficient of $z^{n-1}$ in the product gives $h_n$ using only counts indexed by $m<n$.

## Depends on

- [Rooted non-plane tree](non-plane-tree.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Root decomposition of rooted non-plane trees](non-plane-tree-root-decomposition.md)
- [Ordinary generating function of a multiset class](../ordinary-symbolic-method/multiset-generating-function.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.2, equation (73) and the recursive determination of the counts, p. 71](https://ac.cs.princeton.edu/home/AC.pdf).
