# Log-determinant bound by the effective dimension

Let $N \ge 1$ and $T \ge 1$ be integers, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$0 < \lambda_1 \le \dots \le \lambda_N$ and $\lambda = \lambda_1$, and let $d$ be the
[effective dimension](effective-dimension.md) of $\lambda_1, \dots, \lambda_N$ for the horizon $T$. For vectors
$x_1, \dots, x_T \in \mathbb{R}^N$ with $\lVert x_t \rVert_2 \le 1$ for every $t$, the matrix
$V_T = \Lambda + \sum_{t=1}^T x_t x_t^{\mathsf T}$ satisfies

$$
\log \frac{\det V_T}{\det \Lambda} \le 2d \log\Big(1 + \frac{T}{\lambda}\Big).
$$

## Depends on

- [Effective dimension of a diagonal regularizer](effective-dimension.md)
- [Gram matrix of the actions](elliptical-gram.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Hadamard's inequality](../../../../../LinearAlgebra/positive-definite-matrices/hadamard-s-inequality-and-determinant-bounds-for/det-le-prod-diag.md)

The source bounds $\log(\det V_T / \det \Lambda)$ by the largest value of $\sum_{i=1}^N \log(1 + t_i/\lambda_i)$ over
nonnegative $t_1, \dots, t_N$ with sum $T$ (its Lemma 5, p. 6, proved through its Lemma 4, pp. 11–12). The diagonal
entries of $V_T$ are $\lambda_i + t_i$ with $t_i = \sum_t x_{t,i}^2$ and $\sum_i t_i \le T$, so Hadamard's inequality
gives the same bound. It then splits the sum at $d$: each of the first $d$ terms is at most $\log(1 + T/\lambda)$, and
the others add up to at most $T/\lambda_{d+1}$, which is below $d \log(1 + T/\lambda)$ because $d + 1$ fails the
inequality of the effective dimension (p. 12). When $d = N$ the second sum is empty.

## Sources

- M. Valko, R. Munos, B. Kveton and T. Kocák, "Spectral bandits for smooth graph functions", in *Proceedings of the 31st International Conference on Machine Learning (ICML 2014)*, PMLR 32, 2014; the version read is hal-00986818v3, with the supplementary material, whose PDF pages are used here, <https://inria.hal.science/hal-00986818v3>: Section 4, the assumption on $\Lambda$ and the vectors (p. 4), Lemmas 4, 5 and 6 (p. 6), and their proofs (pp. 11–12).
