# Reynolds-Weir-Cockerham coancestry distance for short-term divergence by drift

For populations diverging by pure drift, the coancestry coefficient satisfies $1-\theta_t = (1-1/(2N))^t$, so $-\ln(1-\theta)$ is a distance that grows linearly in $t/(2N)$.

Let two populations of constant effective size $N$ diploids descend $t$ generations ago from a common ancestral population, evolve by pure random drift without mutation or migration, and let $\theta_t$ be the coancestry coefficient, the probability that two genes drawn from the same population at time $t$ are identical by descent from genes present at the split, relative to the ancestral population.

**Theorem (Reynolds, Weir and Cockerham, 1983).** Then $\theta_0 = 0$ and $1 - \theta_{t+1} = (1 - 1/(2N))(1 - \theta_t)$, so

$$
D_t := -\ln(1-\theta_t) = -t\ln\Bigl(1 - \frac{1}{2N}\Bigr) = \frac{t}{2N} + O\Bigl(\frac{t}{N^2}\Bigr).
$$

The source also gives multi-locus moment estimators of $\theta$ from sample allele frequencies, as ratios of sums of variance components over loci, and their large-sample properties, which yield estimates of $D_t$.

## Depends on

- [Weir–Cockerham estimator of $\theta$ (moment estimator of $F_{ST}$)](../../wright-s-f-statistics/weir-cockerham-theta-estimator.md)
- [Identity by descent under a Wright–Fisher genealogy](../../../population-genetics/effective-population-size/identical-by-descent.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pure-drift model and the recursion for the coancestry coefficient within each population.
2. Solution $1-\theta_t = (1-1/(2N))^t$ and the linear distance $-\ln(1-\theta)$.
3. Ratio-of-sums moment estimator of $\theta$ from multi-locus samples and its properties.

## Sources

- [Reynolds, Weir and Cockerham, *Estimation of the coancestry coefficient: basis for a short-term genetic distance*, Genetics (1983)](https://doi.org/10.1093/genetics/105.3.767)
