# Flat UCB

Let $D \ge 1$ and $0 < \beta < 1$, and for $n \ge 1$ let

$$
\beta_n = \frac{\beta}{2^{D+1}\, n(n+1)}.
$$

Flat UCB is the [bandit tree search](bandit-tree-search.md) on the binary tree of depth $D$ whose bound of a leaf $i$
visited $n_i \ge 1$ times is

$$
B_i = X_{i,n_i} + \sqrt{\frac{\log(1/\beta_{n_i})}{2 n_i}},
$$

and whose bound of a node $i$ that is not a leaf is the larger of the bounds of its two children. A trajectory thus
ends at a leaf of largest bound: Flat UCB runs a UCB algorithm on the leaves.

## Depends on

- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. This page is a definition.

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 4, the bound (6) and the sequence $\beta_n$ (p. 5). The source takes $\beta > 0$; the page takes $\beta < 1$, the range in which its regret bound says something.
- P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, INRIA research report RR-6141, 2007, cited by its printed pages, <https://inria.hal.science/inria-00136198v2>, also arXiv:cs/0703062: Section 4 (p. 10), with $\sqrt{2 \log(1/\beta_n)/n}$ and $\beta_n = \beta/(2^D n(n+1))$ in place of the conference version's terms.
