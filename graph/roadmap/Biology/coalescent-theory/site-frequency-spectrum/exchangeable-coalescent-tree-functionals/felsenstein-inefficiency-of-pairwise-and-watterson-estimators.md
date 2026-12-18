# Felsenstein's theorem on the inefficiency of pairwise and segregating-sites estimators relative to genealogical estimators of theta

If the coalescence times of a sample genealogy are known, the maximum-likelihood estimator of $\theta$ has variance $\theta^2/(n-1)$, whereas the pairwise estimator's variance stays above $2\theta^2/9$ and the segregating-sites estimator's decays only like $1/\log^2 n$.

Let $n \ge 2$ and $\theta \gt 0$. Under Kingman's coalescent with pair coalescence rate $1$, let $T_k$ be the length of the epoch with $k$ lineages and suppose that the genealogy is observed in mutational units, that is, $u_k = \theta T_k/2$ is known for $2 \le k \le n$, as for very long sequences in which divergences are measured without error. Let $d_{ij}$ be the divergence of sequences $i$ and $j$ (twice their coalescence time in mutational units), $L = \sum_k k u_k$ the total tree length in these units, $a_n = \sum_{k=1}^{n-1}1/k$ and $b_n = \sum_{k=1}^{n-1}1/k^2$.

**Theorem (Felsenstein, 1992).** The maximum-likelihood estimator $\hat\theta = \frac{1}{n-1}\sum_{k=2}^{n}k(k-1)u_k$ is unbiased and attains the Cramér-Rao bound, while the pairwise estimator $\hat\theta_\pi = \binom n2^{-1}\sum_{i \lt j}d_{ij}$ and the segregating-sites estimator $\hat\theta_S = L/a_n$ are unbiased with

$$
\operatorname{Var}(\hat\theta) = \frac{\theta^2}{n-1}, \qquad \operatorname{Var}(\hat\theta_\pi) = \frac{2(n^2+n+3)}{9n(n-1)}\,\theta^2, \qquad \operatorname{Var}(\hat\theta_S) = \frac{b_n}{a_n^2}\,\theta^2.
$$

Hence the variance of $\hat\theta_\pi$ tends to $2\theta^2/9$ and that of $\hat\theta_S$ decays like $\pi^2\theta^2/(6\log^2 n)$, while the genealogical estimator converges at rate $n^{-1/2}$: most information about $\theta$ lies in the inter-coalescence times of the genealogy.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Total branch length of a coalescent genealogy](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md)

## Proof depends on

- [Fisher information of the exponential model with a varying rate](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information-exponential.md)
- [Variance of the mean number of pairwise differences](../segregating-sites-and-pairwise-differences/variance-mean-pair-diff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kingman's coalescent, independence of the epochs and the law $u_k \sim \mathrm{Exp}(k(k-1)/\theta)$ in mutational units.
2. The likelihood of $\theta$ given $(u_2,\dots,u_n)$, the maximum-likelihood estimator and its variance, and the Fisher information $(n-1)/\theta^2$.
3. Variances of the mean pairwise divergence and of the scaled total length from the covariances of coalescence times, and the asymptotic relative efficiencies.

## Sources

- [Felsenstein, *Estimating effective population size from samples of sequences: inefficiency of pairwise and segregating sites as compared to phylogenetic estimates*, Genetical Research (1992)](https://doi.org/10.1017/S0016672300030354)
