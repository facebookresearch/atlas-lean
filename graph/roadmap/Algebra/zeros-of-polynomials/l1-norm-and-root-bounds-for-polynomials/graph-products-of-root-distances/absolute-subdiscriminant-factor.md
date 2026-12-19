# Absolute subdiscriminant factor

Let $P\in\mathbb C[X]$ have degree $d\ge1$, leading coefficient $a_d$ and exactly $r$ distinct roots $v_1,\ldots,v_r$ of respective multiplicities $m_1,\ldots,m_r$, so $d=\sum_{j=1}^r m_j$. Use the following normalization for the nonnegative square root of the absolute value of the subdiscriminant of index $d-r$:

$$
|\operatorname{sDisc}_{d-r}(P)|^{1/2}
= |a_d|^{r-1}\left(\prod_{j=1}^{r}m_j\right)^{1/2}
\prod_{1\le i<j\le r}|v_i-v_j|.
$$

The last product uses all pairs of distinct roots and equals one for $r=1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum of the root multiplicities of a split polynomial](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, equation (1), p. 4.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
