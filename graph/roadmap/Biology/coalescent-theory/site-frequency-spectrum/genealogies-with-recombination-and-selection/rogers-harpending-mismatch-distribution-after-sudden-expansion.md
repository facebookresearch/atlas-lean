# Rogers and Harpending's mismatch distribution after a sudden population expansion

After a sudden expansion to a very large size, the distribution of pairwise differences is a Poisson-shifted geometric law whose crest moves with the time since expansion.

Consider a population of constant size $N_0$ that expanded instantaneously $t$ generations ago to a size so large that no pairwise coalescence occurs after the expansion. Let $u$ be the mutation rate per sequence per generation under infinite sites, and set $\tau = 2ut$ and $\theta_0 = 2N_0u$. Let $F_i(\tau)$ be the probability that two sequences sampled at the present differ at exactly $i$ sites.

**Theorem (Rogers and Harpending, 1992).** For every $i \ge 0$,

$$
F_i(\tau) = e^{-\tau}\sum_{j=0}^{i}\frac{\tau^{\,i-j}}{(i-j)!}\,\frac{\theta_0^{\,j}}{(\theta_0+1)^{j+1}}.
$$

Thus the mismatch distribution is the convolution of a Poisson law with mean $\tau$ and the geometric constant-size law with mean $\theta_0$; for large $\tau$ it is unimodal with mode near $\tau$, which allows moment estimation of $\tau$ and $\theta_0$. The source also gives the analogous formula when the post-expansion size is finite.

## Depends on

- [Variance of the mean number of pairwise differences](../segregating-sites-and-pairwise-differences/variance-mean-pair-diff.md)
- [The time-changed coalescent as the limit of a Wright–Fisher model of varying size](../site-frequency-spectrum-under-variable-populatio/derivation-of-the-time-changed-coalescent-from-a.md)

## Proof depends on

- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)
- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../../Probability/distributions/continuous/has-law-sum-hypoexp-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pairwise coalescence under a two-epoch size history and the geometric constant-size mismatch law $\theta^j/(\theta+1)^{j+1}$.
2. Poisson number of mutations on the two lineages during the recent epoch and the convolution formula.
3. Shape of the mismatch distribution and the moment estimators of $\tau$ and $\theta_0$.

## Sources

- [Rogers and Harpending, *Population growth makes waves in the distribution of pairwise genetic differences*, Molecular Biology and Evolution (1992)](https://doi.org/10.1093/oxfordjournals.molbev.a040727)
