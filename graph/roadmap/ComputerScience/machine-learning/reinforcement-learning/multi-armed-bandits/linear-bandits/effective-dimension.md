# Effective dimension of a diagonal regularizer

Let $N \ge 1$ and $T \ge 1$ be integers, and let $\lambda_1 \le \lambda_2 \le \dots \le \lambda_N$ be positive real
numbers, with $\lambda = \lambda_1$ the smallest. The effective dimension for the horizon $T$ is the largest
$d \in \{1, \dots, N\}$ with

$$
(d - 1)\, \lambda_d \le \frac{T}{\log(1 + T/\lambda)}.
$$

It exists, since $d = 1$ satisfies the inequality.

## Depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

None. This page is a definition.

## Sources

- M. Valko, R. Munos, B. Kveton and T. Kocák, "Spectral bandits for smooth graph functions", in *Proceedings of the 31st International Conference on Machine Learning (ICML 2014)*, PMLR 32, 2014; the version read is hal-00986818v3, with the supplementary material, whose PDF pages are used here, <https://inria.hal.science/hal-00986818v3>: Section 4, the diagonal matrix $\Lambda$ with entries $0 < \lambda = \lambda_1 \le \dots \le \lambda_N$, and Definition 1 (p. 4); Algorithm 1 computes $d$ as this maximum (p. 5). The source takes the maximum over the indices $d$ at which $\lambda_d$ is defined, $1 \le d \le N$.
