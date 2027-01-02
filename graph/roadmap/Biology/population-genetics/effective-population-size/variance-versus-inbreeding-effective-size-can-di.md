# Variance and inbreeding effective sizes differ when population size changes

Consider a neutral Wright–Fisher population with $N_s$ diploid individuals in generation
$s=0,1,\ldots$, where each $N_s$ is a positive integer. At a biallelic locus without mutation,
form the $2N_{t+1}$ gene copies of generation $t+1$ by drawing independently and uniformly,
with replacement, from the $2N_t$ copies of generation $t$. Selfing is allowed.

Write $p_s$ for the frequency of one allele and $h_s$ for the probability that two distinct
copies drawn uniformly in generation $s$ are not identical by descent. Use the
[one-generation effective sizes](effective-population-size-definitions.md) for this same step:
$N_e^{(v)}(t)$ matches the conditional variance of $p_{t+1}$ at a parental frequency
$0<p_t<1$, and $N_e^{(i)}(t)$ matches the factor $h_{t+1}/h_t$ for $h_t>0$.

The variance effective size is the offspring census size, and the inbreeding effective size
is the parental census size:

$$
N_e^{(v)}(t)=N_{t+1}, \qquad N_e^{(i)}(t)=N_t.
$$

The variance effective size is larger when the population grows, and the inbreeding effective
size is larger when it shrinks. At constant size the two agree.

## Depends on

- [Wright–Fisher genealogy under fluctuating population size](genealogy.md)
- [Allele frequency of a Wright–Fisher state](../wright-fisher-markov-chain/coe-z.md)
- [Identity by descent under a Wright–Fisher genealogy](identical-by-descent.md)
- [Probability of non-identity by descent under fluctuating population size](non-identity-prob.md)
- [Inbreeding, variance and eigenvalue effective population sizes](effective-population-size-definitions.md)

## Proof depends on

- [Wright–Fisher forward recursion for allele counts under piecewise-constant size](../../detecting-selection/time-series-selection-inference-under-population-size-change/wright-fisher-forward-recursion-under-piecewise-constant-size.md), the one-step count transition with no selection or mutation
- [Bernoulli random variable](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md), for the indicators of the sampled allele
- [Variance of a binomial random variable](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md)
- [Variance of an affine image](../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md)
- [Effective population size under fluctuating population size](effective-size-under-fluctuating-population-size.md), the one-step recursion for non-identity

## Sources

- O. Hössjer, L. Laikre and N. Ryman, [*Allele Frequency Spectra as a General Tool for Modeling Genetic Diversity*](https://pmc.ncbi.nlm.nih.gov/articles/PMC13190779/), Acta Biotheoretica 74 (2026), article 19, §2.1, equation (1) and the Wright–Fisher case preceding it; §4, the Wright–Fisher equality immediately after (32); Appendix A.1, (A.2) and (A.10) with mutation probability zero.
- R. S. Waples, [*The $N_e/N$ ratio in applied conservation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC11078298/), Evolutionary Applications 17 (2024), e13695, §2.3.2, paragraph after (2) (ordering under growth and decline, equality at constant size).
- E. M. Jewett, M. Steinrücken and Y. S. Song, [*The Effects of Population Size Histories on Estimates of Selection Coefficients from Time-Series Genetic Data*](https://pmc.ncbi.nlm.nih.gov/articles/PMC5062326/), Molecular Biology and Evolution 33 (2016), 3002–3027, Methods, (2)–(5) (allele-count transition).
- J. Felsenstein, [*Theoretical Evolutionary Genetics*](https://felsenst.github.io/pgbook/pgbook.pdf), University of Washington, GENOME 562, December 2019, §VI.6, p. 263 (the two comparisons), and §VI.7, p. 269, (VI-39)–(VI-42) (inbreeding under varying size).
