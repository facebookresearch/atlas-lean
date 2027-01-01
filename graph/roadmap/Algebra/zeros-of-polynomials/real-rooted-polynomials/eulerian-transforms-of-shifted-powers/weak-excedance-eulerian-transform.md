# The Eulerian transformation with weak excedances

Write $S_k$ for the permutations of $\{1,\ldots,k\}$ and let $S_0$ consist of the empty permutation. A **weak excedance** of $\sigma$ is an index $i$ with $\sigma(i)\ge i$, including a fixed point. In this convention the Eulerian polynomials are

$$
A_k(t)=\sum_{\sigma\in S_k} t^{|\{i:\sigma(i)\ge i\}|},\qquad A_0(t)=1,\quad A_1(t)=t.
$$

The **Eulerian transformation** is the real-linear map $\mathcal A:\mathbb R[t]\to\mathbb R[t]$ specified by $\mathcal A(t^k)=A_k(t)$ for every $k\ge0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Linear map](../../../modules/linear-map.md)
- [Number of excedances](../../../../Combinatorics/stirling-bell-eulerian/eulerian-numbers/associated-stirling-eulerian-numbers/excedance-count.md) for the strict count, before including fixed points.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), §1, p. 1, and §3, p. 4, for the distinction between strict excedances and fixed points. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
