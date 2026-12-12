# Zivkovic and Wiehe's second-order moments of segregating sites and the site frequency spectrum under variable population size

Under a deterministic population-size history, the covariances of the site frequency spectrum and the variance of the number of segregating sites are explicit linear combinations of second moments of coalescence times.

Let $n \ge 2$ and let the population size $N(t) \gt 0$ be a deterministic piecewise-continuous function of backward time with $N(t) \le N_{\max} \lt \infty$ for all $t$, so that every epoch has an exponentially bounded tail and finite second moment, so that the genealogy of a sample is the time-changed Kingman coalescent with epoch lengths $T_n, \dots, T_2$ (time during which there are $k$ lineages). Mutations occur at rate $\theta/2$ per lineage, and $\xi_i$ is the number of sites with $i$ derived copies.

**Theorem (Živković and Wiehe, 2008).** With $L_i$ the total length of branches subtending $i$ leaves,

$$
\operatorname{Cov}(\xi_i,\xi_j) = \frac{\theta}{2}\,\delta_{ij}\,\mathbb E[L_i] + \frac{\theta^2}{4}\operatorname{Cov}(L_i,L_j), \qquad \mathbb E[L_iL_j] = \sum_{k,l=2}^{n} kl\,\mathbb E[T_kT_l]\,p_{n}(i,j;k,l),
$$

where the weights $p_n(i,j;k,l)$ are explicit combinatorial probabilities that do not depend on the size history, and the joint moments $\mathbb E[T_kT_l]$ are explicit functionals of $N(\cdot)$. In particular the variance of the number of segregating sites and of every linear neutrality statistic is a finite explicit expression.

## Depends on

- [The time-changed coalescent as the limit of a Wright–Fisher model of varying size](../site-frequency-spectrum-under-variable-populatio/derivation-of-the-time-changed-coalescent-from-a.md)
- [Total branch length of a coalescent genealogy](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md)

## Proof depends on

- [Fu's covariance matrix $\sigma_{ij}$](../fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The time-changed coalescent for a deterministic size history and independence of tree topology from epoch lengths.
2. Conditional Poisson structure of mutations given the genealogy and the random-joining weights $p_n(i,j;k,l)$.
3. Computation of $\mathbb E[T_kT_l]$ and assembly of the closed-form second moments.

## Sources

- [Živković and Wiehe, *Second-Order Moments of Segregating Sites Under Variable Population Size*, Genetics (2008)](https://doi.org/10.1534/genetics.108.091231)
