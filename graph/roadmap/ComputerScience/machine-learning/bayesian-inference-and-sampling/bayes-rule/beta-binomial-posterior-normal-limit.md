# Bernstein–von Mises for the Beta–Binomial allele-frequency posterior

Fix real $a,b>0$ and a true allele frequency $p_0\in(0,1)$. For each positive
integer $M$, let the observed count $K_M$ have law $\mathrm{Bin}(M,p_0)$.
Use the likelihood $\mathrm{Bin}(M,p)$ for $p\in[0,1]$ and the prior
$\mathrm{Beta}(a,b)$ on $p$. Write $\Pi_{M,k}$ for the
[posterior](../conjugate-priors/posterior-binomial-kernel-beta-measure.md)
$\mathrm{Beta}(a+k,b+M-k)$ at each count $k\in\{0,\ldots,M\}$.

For every $\varepsilon>0$,

$$
\lim_{M\to\infty}\Pr_{p_0}\!\left\{
  d_{\mathrm{TV}}\!\left(\Pi_{M,K_M},
    \mathcal N\!\left(\frac{K_M}{M},\frac{p_0(1-p_0)}{M}\right)\right)
    >\varepsilon\right\}=0.
$$

Here the probability is over the count, not the prior. The second parameter
of $\mathcal N$ is its variance, and $d_{\mathrm{TV}}$ is the supremum of
the absolute difference in probabilities over Borel subsets of $\mathbb R$.

## Depends on

- [Binomial likelihood kernel](../conjugate-priors/binomial-kernel.md)
- [Beta measure on the real line](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure.md)
- [Gaussian distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Total variation distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Beta–binomial conjugacy](../conjugate-priors/posterior-binomial-kernel-beta-measure.md)
- [Binomial law of a sum of independent identically distributed Bernoulli variables](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Strong law of large numbers for the sample mean](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Binary Pinsker inequality](../../../../InformationTheory/information-inequalities/binary-pinsker-of-mem-icc.md)
- [Scalar Bernstein–von Mises theorem with a quadratic expansion](scalar-bernstein-von-mises-quadratic-expansion.md)
- [Invariance of total variation under a measurable equivalence](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-map-measurable-equi.md)
- [Subsequence criterion for convergence in probability](../../../../Probability/convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Expansion

Check the beta prior and posterior, the local quadratic bound at the sample proportion, and separation away from it.
Verify the Bernoulli strong law applies, the affine rescaling preserves total variation, and the limit in probability depends only on the count marginals.

## Sources

- J. W. Miller, [*Asymptotic Normality, Concentration, and Coverage of Generalized Posteriors*](https://www.jmlr.org/papers/volume22/20-469/20-469.pdf), *Journal of Machine Learning Research* 22(168), 2021, §3, pp. 5–7, Theorem 4, equations (3.1) and (3.4), and Theorem 5, case (2), for the general Bernstein–von Mises framework. The Beta–Binomial statement is derived here from that framework.
- [Beta–binomial conjugacy](../conjugate-priors/posterior-binomial-kernel-beta-measure.md), `Cslib.MachineLearning.Bayesian.posterior_binomialKernel_betaMeasure`, for the posterior at each count.
