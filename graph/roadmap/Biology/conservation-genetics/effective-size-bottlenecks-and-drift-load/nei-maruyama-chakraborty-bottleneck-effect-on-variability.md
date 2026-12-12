# Nei-Maruyama-Chakraborty theorem on the bottleneck effect on heterozygosity and number of alleles

A population bottleneck reduces heterozygosity only by the factor $\prod(1-1/(2N_i))$ over the bottleneck generations but removes rare alleles much more strongly, especially when recovery is fast.

Consider a diploid population with sizes $N_0, N_1, \dots$ in successive generations under neutral drift, initially with allele frequencies $p_1,\dots,p_m$ and heterozygosity $H_0 = 1 - \sum_j p_j^2$, and let $H_t$ be the expected heterozygosity at generation $t$ in the absence of mutation.

**Theorem (Nei, Maruyama and Chakraborty, 1975).** Then

$$
H_t = H_0\prod_{i=0}^{t-1}\Bigl(1 - \frac{1}{2N_i}\Bigr), \qquad \mathbb E[n_a] = \sum_{j=1}^{m}\bigl(1 - (1-p_j)^{2N_0}\bigr),
$$

where $n_a$ is the number of alleles surviving a one-generation bottleneck of $N_0$ individuals. Thus a short bottleneck followed by rapid growth removes little heterozygosity but many rare alleles; with infinite-alleles mutation at rate $\mu$, heterozygosity recovers on a time scale of order $1/\mu$ generations, and the source computes the trajectories for logistic growth after the bottleneck.

## Depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
- [Harmonic mean of the population sizes](../../population-genetics/effective-population-size/harmonic-mean-size.md)

## Proof depends on

- [Limit $\theta/(1+\theta)$ of the equilibrium heterozygosity](../../population-genetics/allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/tendsto-one-sub-eq-homozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Heterozygosity recursion under drift with time-varying size, and its solution.
2. Expected number of alleles retained after sampling $2N_0$ genes, dominated by the loss of rare alleles.
3. Bottleneck followed by logistic growth with mutation: trajectories and recovery times.

## Sources

- [Nei, Maruyama and Chakraborty, *The bottleneck effect and genetic variability in populations*, Evolution (1975)](https://doi.org/10.1111/j.1558-5646.1975.tb00807.x)
