# Infinite-alleles limits of finite-allele diffusions

Let $K\ge 2$ be the number of alleles in a neutral Wright–Fisher diffusion.
Each of the $N$ gene copies mutates at total rate $u>0$, choosing uniformly
among the other $K-1$ types. Write $\theta=2Nu$ and
$\varepsilon=\theta/(K-1)$. In the [parent-independent generator](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
the rate from one type to each distinct type is $\varepsilon/2$ in diffusion
time. The [stationary law](dirichlet-stationary-law-under-parent-independent-mutation.md)
is symmetric Dirichlet with parameter $\varepsilon$ per allele (Wright 1949).

More generally, let $X^{(K)}$ have this symmetric Dirichlet law with any
$\varepsilon=\varepsilon_K>0$ such that $K\varepsilon_K\to\theta>0$.
Rank the coordinates in decreasing order, counting ties with multiplicity
and padding the sequence with zeros. For every fixed integer $j\ge 1$,
the $j$ largest coordinates converge jointly in distribution as
$K\to\infty$ to the first $j$ coordinates of a Poisson–Dirichlet sequence
with parameter $\theta$ (Kingman 1975). The Poisson–Dirichlet law also
describes the [ranked frequencies at stationarity](../fleming-viot-processes/ranked-frequencies-are-poisson-dirichlet.md)
in the infinitely-many-neutral-alleles model (Watterson 1976; Ethier and Kurtz 1981).

For the symmetric law, each coordinate has mean $1/K$ and variance
$(1/K)(1-1/K)/(1+K\varepsilon)$ (Kotz, Balakrishnan and Johnson 2000,
Chapter 49). The expected homozygosity is

$$\mathbb E\left[\sum_{i=1}^K (X_i^{(K)})^2\right]
=\frac{1+\varepsilon}{1+K\varepsilon}.$$

For $\varepsilon=\theta/(K-1)$ with $\theta>0$ fixed, its limit is
$1/(1+\theta)$. This is also the [Kimura–Crow limit](../../allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/tendsto-eq-homozygosity.md)
for increasing population size in the infinite-alleles model (Kimura and Crow 1964).

For a fixed sample size, distinguish the [Dirichlet–multinomial counts by allele](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/lintegral-multinomial-real-dirichlet-mea.md)
from the [partition of sample positions by allele](tie-partitions-of-symmetric-dirichlet-samples.md).
The [Chinese restaurant limit of the partition formula](../../../../Probability/bayesian-statistics/infinite-mixture-models/tendsto-finite-partition-prob.md)
holds at fixed total concentration $\alpha=K\varepsilon$. The
[Ewens law](../../allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/crp-map-block-sizes.md)
describes the block sizes of that limiting partition. Under the mutation
scaling $\varepsilon=\theta/(K-1)$, the total concentration varies with $K$.

## Depends on

- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
- [Dirichlet distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)
- [Homozygosity](../../allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/homozygosity.md)
- [Decreasing rearrangement](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/rank-desc.md)
- [Poisson–Dirichlet law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/pd-measure.md)
- [Convergence in distribution](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [The multinomial sampling model](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/categorical-seq-kernel.md)
- [Dirichlet–multinomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/dirichlet-multinomial-real.md)
- [Tie partition of a sequence of draws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/tie-partition.md)
- [Multiset of block sizes](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/block-sizes.md)
- [Ewens sampling formula](../../allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)

## Proof depends on

- [Uniqueness of the Dirichlet stationary law under parent-independent mutation](dirichlet-stationary-law-under-parent-independent-mutation.md)
- [Mean of the Dirichlet distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/lintegral-dirichlet-measure-apply.md)
- [Second moments of the Dirichlet distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/lintegral-mul-dirichlet-measure.md)
- [Measurability of decreasing rearrangement](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/measurable-rank-desc-seq.md)
- [Dirichlet–multinomial law of the counts](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/lintegral-multinomial-real-dirichlet-mea.md)
- [Tie partitions of samples from symmetric Dirichlet frequencies](tie-partitions-of-symmetric-dirichlet-samples.md)
- [Limit of the partition formula at fixed total concentration](../../../../Probability/bayesian-statistics/infinite-mixture-models/tendsto-finite-partition-prob.md)
- [Partition probabilities of the Chinese restaurant process](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-to-real.md)
- [Ewens law of the block sizes in the Chinese restaurant process](../../allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/crp-map-block-sizes.md)

## Expansion

1. Mean homozygosity and its limit for $\varepsilon=\theta/(K-1)$.
2. Kingman's ranked limit, including the normalized gamma representation and its link to [GEM weights](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md).
3. The Ewens limit for block sizes at varying total concentration $K\varepsilon_K\to\theta>0$.

## Sources

- J. F. C. Kingman, Random discrete distributions, J. R. Stat. Soc. Ser. B 37 (1975), 1–22.
- G. A. Watterson, The stationary distribution of the infinitely-many neutral alleles diffusion model, J. Appl. Probab. 13 (1976), 639–651.
- S. N. Ethier and T. G. Kurtz, The infinitely-many-neutral-alleles diffusion model, Adv. Appl. Probab. 13 (1981), 429–452.
- S. Wright, Adaptation and selection, in *Genetics, Paleontology and Evolution* (G. L. Jepsen, E. Mayr and G. G. Simpson, eds.), Princeton University Press (1949), 365–389.
- S. Kotz, N. Balakrishnan and N. L. Johnson, *Continuous Multivariate Distributions, Vol. 1: Models and Applications*, 2nd ed., Wiley (2000), Chapter 49.
- M. Kimura and J. F. Crow, The number of alleles that can be maintained in a finite population, Genetics 49 (1964), 725–738. <https://doi.org/10.1093/genetics/49.4.725>
- D. A. Dawson and S. Feng, Asymptotic behavior of the Poisson–Dirichlet distribution for large mutation rate, Ann. Appl. Probab. 16 (2006), 562–582, Section 1.
