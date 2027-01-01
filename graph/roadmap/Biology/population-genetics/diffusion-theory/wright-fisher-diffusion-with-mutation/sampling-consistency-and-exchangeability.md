# Sampling consistency and exchangeability for diffusion samples

Let $K\ge 1$ and $n\ge 0$ be integers. Let $p=(p_1,\ldots,p_K)$ be a random vector of allele frequencies, with $p_i\ge 0$ and $\sum_i p_i=1$. Given $p$, sample $n$ genes independently, each of type $i$ with probability $p_i$. Write $Y_1,\ldots,Y_n$ for their types in sampling order.

For any integer $0\le m\le n$ and any fixed distinct positions $j_1,\ldots,j_m$ in $\{1,\ldots,n\}$, the tuple $(Y_{j_1},\ldots,Y_{j_m})$ has the law of an ordered sample of size $m$. This holds both conditionally on $p$ and after averaging over the same law of $p$. It includes exchangeability under every permutation, consistency on deleting the last gene when $n\ge 1$, and the empty sample when $m=0$.

Suppose now that $p$ has the Dirichlet law with parameters $\alpha_1,\ldots,\alpha_K>0$, as when sampling at a fixed time from a Wright–Fisher diffusion in [Dirichlet equilibrium](dirichlet-stationary-law-under-parent-independent-mutation.md). Here $K$ is finite; see also the [infinite-alleles limit](infinite-alleles-and-finite-allele-limits.md).

The count vector $X=(X_1,\ldots,X_K)$, where $X_i=\#\{r\in\{1,\ldots,n\}:Y_r=i\}$, has the [Dirichlet–multinomial law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/lintegral-multinomial-real-dirichlet-mea.md) with $n$ trials and parameters $\alpha_1,\ldots,\alpha_K$. See the [mean](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sum-mul-dirichlet-multinomial-real.md), [second factorial moment](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sum-mul-sub-one-dirichlet-multinomial-re.md) and [variance](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sum-sq-sub-dirichlet-multinomial-real.md) of each count. For $K\ge 2$, $X_i$ has the beta-binomial law with $n$ trials and shapes $\alpha_i$ and $\sum_{j\ne i}\alpha_j$. For $K=1$, $X_1=n$ almost surely.

## Depends on

- [Probability vectors](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/prob-vectors.md)
- [The multinomial sampling model](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/categorical-seq-kernel.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Dirichlet distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)
- [Label counts](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/counts.md)
- [Dirichlet–multinomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/dirichlet-multinomial-real.md)
- [Beta-binomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/beta-binomial/beta-binomial-pmf.md)

## Proof depends on

- [Categorical sequence kernel as product law](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-posteriors-and-finite-model-bayes-rule/categorical-seq-kernel-eq-pi-categorical.md)
- [The Dirichlet distribution is concentrated on the open simplex](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/ae-dirichlet-measure.md)
- [Multinomial distribution of the counts of independent draws](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/has-law-fin-histogram.md)
- [The Dirichlet–multinomial law is a Dirichlet mixture of multinomial laws](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/lintegral-multinomial-real-dirichlet-mea.md)
- [Rising-factorial form of the marginal likelihood](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-marginal-eq-prod-asc-pochhamme.md)
- [Normalization of the Dirichlet–multinomial law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sum-dirichlet-multinomial-real.md)

## Sources

- J. E. Mosimann, On the compound multinomial distribution, the multivariate $\beta$-distribution, and correlations among proportions, Biometrika 49 (1962), 65–82.
- Y. Zhang, H. Zhou, J. Zhou and W. Sun, Regression models for multivariate count data, J. Comput. Graph. Statist. 26 (2017), 1–13, Section 3, eq. (2) (the Dirichlet-multinomial probability mass function, credited to Mosimann 1962). Open copy at PMC: <https://pmc.ncbi.nlm.nih.gov/articles/PMC5365157/>. <https://doi.org/10.1080/10618600.2016.1154063>
- Zhang, Zhou, Zhou and Sun (2017), Section 3, moment display following eq. (2) and Dirichlet–multinomial specialisation following eq. (6); Section 4.1, paragraph following the display for $E(k_{ij})$ (beta-binomial marginals).
- Mathlib v4.36.0, `MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj` and `MeasureTheory.Measure.infinitePi_eq_pi` (restriction of product laws), `MeasureTheory.Measure.map_comp` and `MeasureTheory.Measure.comp_congr` (pushforward of mixtures).
