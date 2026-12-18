# Excoffier-Smouse-Quattro analysis of molecular variance and Phi-statistics

For haplotypes with squared Euclidean distances, the total sum of squared deviations splits into among- and within-population parts, giving variance components and $\Phi$-statistics that reduce to $F$-statistics for 0-1 distances.

Let $P \ge 2$ populations contain $N_p \ge 1$ haplotypes each, with $N = \sum_p N_p \gt P$ so that at least one population has two haplotypes, and let $\delta^2_{jk}$ be a squared Euclidean distance between haplotypes $j$ and $k$. Define $\mathrm{SSD}(T) = (2N)^{-1}\sum_{j,k}\delta^2_{jk}$ over all pairs, $\mathrm{SSD}(\mathrm{WP}) = \sum_p (2N_p)^{-1}\sum_{j,k \in p}\delta^2_{jk}$ and $\mathrm{SSD}(\mathrm{AP}) = \mathrm{SSD}(T) - \mathrm{SSD}(\mathrm{WP})$, with mean squared deviations obtained by dividing by $P-1$ and $N-P$.

**Theorem (Excoffier, Smouse and Quattro, 1992).** $\mathrm{SSD}(\mathrm{AP}) \ge 0$, and under the random-effects model with among-population variance $\sigma_a^2$ and within-population variance $\sigma_b^2$, $\mathbb E[\mathrm{MSD}(\mathrm{WP})] = \sigma_b^2$ and $\mathbb E[\mathrm{MSD}(\mathrm{AP})] = n\sigma_a^2 + \sigma_b^2$ with $n = (N - \sum_p N_p^2/N)/(P-1)$. When the population variance components satisfy $\sigma_a^2 + \sigma_b^2 \gt 0$, the parameter

$$
\Phi_{ST} = \frac{\sigma_a^2}{\sigma_a^2 + \sigma_b^2}
$$

coincides with the corresponding Weir-Cockerham $F$-statistic when all $\delta^2_{jk} \in \{0,1\}$; hierarchical versions $\Phi_{CT}$, $\Phi_{SC}$ arise in the same way, and significance is assessed by permuting haplotypes among populations. The sample estimate $\hat\Phi_{ST} = \hat\sigma_a^2/(\hat\sigma_a^2 + \hat\sigma_b^2)$, with the components estimated from the mean squared deviations, is undefined when $\hat\sigma_a^2 + \hat\sigma_b^2 = 0$, for example when all sampled haplotypes are identical, which can occur with positive probability even when $\sigma_a^2 + \sigma_b^2 \gt 0$.

## Depends on

- [Wright's hierarchical F-statistics identity](../../wright-s-f-statistics/hierarchical-f-statistics.md)
- [Weir–Cockerham estimator of $\theta$ (moment estimator of $F_{ST}$)](../../wright-s-f-statistics/weir-cockerham-theta-estimator.md)

## Proof depends on

- [Wahlund identity](../patterson-s-f-statistics/wahlund.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Squared Euclidean distance matrices and the identity expressing sums of squared deviations through pairwise distances.
2. Hierarchical decomposition and expected mean squares under a random-effects model.
3. Definition of $\Phi$-statistics, reduction to $F$-statistics for 0-1 distances, and permutation tests.

## Sources

- [Excoffier, Smouse and Quattro, *Analysis of molecular variance inferred from metric distances among DNA haplotypes: application to human mitochondrial DNA restriction data*, Genetics (1992)](https://doi.org/10.1093/genetics/131.2.479)
