# Vector divided differences as linear combinations

Let $n\ge1$ and let $z_1,\ldots,z_n$ be pairwise distinct complex numbers. For a function $F:\mathbb C\to\mathbb C^m$, its divided difference is

$$
F[z_1,\ldots,z_n]=\sum_{h=1}^n
\left(\prod_{\substack{1\le i\le n\\i\ne h}}(z_h-z_i)^{-1}\right)F(z_h).
$$

For a single node the coefficient is the empty product, one.

## Depends on

- [Scalar and vector divided differences at complex nodes](complex-divided-differences.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, Lemma 5, p. 3.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
