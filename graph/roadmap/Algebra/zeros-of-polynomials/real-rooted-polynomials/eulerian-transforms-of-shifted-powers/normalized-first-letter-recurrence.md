# Normalized first-letter polynomials for a fixed shift

Fix a real number $q$ with $0<q\le1$. Define rows of polynomials $p_{n,i}\in\mathbb R[t]$ for $n\ge1$ and $1\le i\le n$ by $p_{1,1}=1$ and the recurrence

$$
p_{n+1,1}=(t+q)p_{n,1}+\sum_{k=2}^{n}p_{n,k},
$$

$$
p_{n+1,i}=t\sum_{k=1}^{i-1}p_{n,k}+\sum_{k=i}^{n}p_{n,k}\qquad (2\le i\le n+1).
$$

Empty sums are zero. Only the first entry uses the coefficient $t+q$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), §4, proof of Theorem 4.4, equations (7) and (8) and the initial row, p. 8. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
