# Divided difference of a complex monomial

Let $n\ge1$ and let $z_1,\ldots,z_n$ be pairwise distinct complex numbers. Fix an integer $p\ge0$ and put $f(z)=z^p$, with $z^0=1$ also at $z=0$. Then

$$
f[z_1,\ldots,z_n]=
\begin{cases}
\displaystyle\sum_{t_1+\cdots+t_n=p-n+1}\prod_{j=1}^n z_j^{t_j} & n\le p+1,\\
0 & n\ge p+2.
\end{cases}
$$

The sum ranges over ordered $n$-tuples of nonnegative integers with the indicated total.

## Depends on

- [Scalar and vector divided differences at complex nodes](complex-divided-differences.md)
- [Weak composition](../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, Lemma 6, p. 3.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
