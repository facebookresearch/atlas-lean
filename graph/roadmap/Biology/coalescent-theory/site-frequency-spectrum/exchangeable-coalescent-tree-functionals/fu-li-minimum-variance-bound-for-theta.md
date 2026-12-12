# Fu and Li's minimum-variance bound for unbiased estimators of the population mutation rate

If the data are the numbers of mutations arising while the genealogy has $k$ lineages, with the epoch lengths unobserved, no unbiased estimator of $\theta$ has variance below $\theta/\sum_{k=1}^{n-1}1/(k+\theta)$.

Let $n \ge 2$ and $\theta \gt 0$. Under Kingman's coalescent with mutations at rate $\theta/2$ per lineage, let $T_j$ be the length of the epoch with $j$ lineages, $2 \le j \le n$, and let $M_j$ be the number of mutations arising during it, so that $M_j$ given $T_j$ is Poisson with mean $j\theta T_j/2$. The observed data are $(M_2,\dots,M_n)$; the epoch lengths are integrated out.

**Theorem (Fu and Li, 1993).** The $M_j$ are independent and geometric, $P(M_j = m) = \frac{j-1}{j-1+\theta}\bigl(\frac{\theta}{j-1+\theta}\bigr)^m$, the Fisher information of $(M_2,\dots,M_n)$ about $\theta$ is $\sum_{k=1}^{n-1}\frac{1}{\theta(k+\theta)}$, and every unbiased estimator $\hat\theta$ of $\theta$ based on these data satisfies

$$
\operatorname{Var}(\hat\theta) \ge \frac{\theta}{\sum_{k=1}^{n-1}\frac{1}{k+\theta}}.
$$

Watterson's estimator $\sum_jM_j/a_n$, with $a_n = \sum_{k=1}^{n-1}1/k$, is such an estimator, so its variance is at least the bound, which is of order $\theta/\log n$; at $n = 2$ both equal $\theta(1+\theta)$. The bound concerns this observation scheme only: if the branch lengths were also observed, the information would be $\mathbb E[L_n]/(2\theta) = a_n/\theta$, which is larger.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)

## Proof depends on

- [Fisher information adds over iid observations](../../../../Probability/not-yet-classified/part-16/fisher-information-iid.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Independence of the epoch lengths and of the Poisson mutation counts in Kingman's coalescent, and the geometric law of each $M_j$.
2. The score of a geometric observation and its variance $1/(\theta(j-1+\theta))$, and additivity of Fisher information over independent epochs.
3. The Cramér-Rao inequality and the comparison with Watterson's estimator and with the information when branch lengths are known.

## Sources

- [Fu and Li, *Maximum likelihood estimation of population parameters*, Genetics (1993)](https://doi.org/10.1093/genetics/134.4.1261)
