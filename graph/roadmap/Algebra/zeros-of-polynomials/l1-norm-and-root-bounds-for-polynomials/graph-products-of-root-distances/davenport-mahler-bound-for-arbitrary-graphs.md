# Davenport–Mahler bound for arbitrary graphs on roots

Let $P\in\mathbb C[X]$ have degree $d\ge1$, leading coefficient $a_d$ and exactly $r$ distinct roots $v_1,\ldots,v_r$ of respective multiplicities $m_1,\ldots,m_r$, so $d=\sum_{j=1}^r m_j$. Let $G=(V,E)$ be any simple undirected graph on a subset $V\subseteq\{v_1,\ldots,v_r\}$. Use the multiplicative Mahler measure $M(P)$ and the subdiscriminant factor $A(P)$ given by

$$
M(P)=|a_d|\prod_{j=1}^r\max\{1,|v_j|\}^{m_j},
$$

$$
A(P)=|\operatorname{sDisc}_{d-r}(P)|^{1/2}
=|a_d|^{r-1}\sqrt{\prod_{j=1}^r m_j}\prod_{1\le i<j\le r}|v_i-v_j|.
$$

Both use all the roots of $P$. With each edge counted once,

$$
\prod_{\{u,v\}\in E}|u-v|\ge
A(P)M(P)^{-(r-1)}\left(\frac r{\sqrt 3}\right)^{-|E|}
r^{-r/2}\,3^{-\min\{d,2d-2r\}/6}.
$$

There is no orientation or degree restriction on the graph. The case $r=1$ is included and every empty product is one.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum of the root multiplicities of a split polynomial](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Product of the edge lengths on polynomial roots](product-of-edge-lengths.md)
- [Multiplicative Mahler measure as a root product](mahler-measure-as-a-root-product.md)
- [Absolute subdiscriminant factor](absolute-subdiscriminant-factor.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Vandermonde determinant](vandermonde-determinant.md)
- [Edge factors in the Vandermonde determinant](edge-factors-in-the-vandermonde-determinant.md)
- [Bound on the divided-difference determinant](bound-on-the-divided-difference-determinant.md)
- [Product bound for positive multiplicities](product-of-root-multiplicities.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, Theorem 3, p. 2; proof, pp. 3–5, equations (1)–(4).
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
