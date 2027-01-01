# Null limit of the allelic test under inbreeding

Let $(X_i,Y_i)$ be independent, identically distributed pairs of random variables. Here $X_i\in\{0,1,2\}$ counts copies of one allele and $Y_i\in\{0,1\}$ indicates a case. Under the null, $X_i$ and $Y_i$ are independent and $\Pr(Y_i=1)=\rho\in(0,1)$. Fix $0<p<1$, $q=1-p$ and $0\le F\le1$. In order of increasing score the probabilities for $X_i$ are

$$
q^2+Fpq,\quad 2pq(1-F),\quad p^2+Fpq.
$$

For the first $N\ge1$ subjects let $R,S$ count cases and controls, $\bar X_1,\bar X_0$ be the group means and $\bar X$ the pooled mean. Put $\hat p=\bar X/2$ and $v_N=N^{-1}\sum_{i=1}^N(X_i-\bar X)^2$. Let $T_A$ be Pearson's statistic for the case and control rows of allele counts and $T_C$ the Cochran–Armitage statistic for the genotype counts with scores $0,1,2$. When both groups are present and the respective denominators are positive, these are

$$
T_A=\frac{(\bar X_1-\bar X_0)^2}{2\hat p(1-\hat p)(1/R+1/S)},\qquad
T_C=\frac{(\bar X_1-\bar X_0)^2}{v_N(1/R+1/S)}.
$$

Set both statistics to zero if a group is absent. Otherwise set each statistic to zero if its own denominator vanishes.

As $N\to\infty$, with $Z$ of law $\chi^2_1$,

$$
T_C\Rightarrow Z,\qquad T_A\Rightarrow (1+F)Z.
$$

For any fixed cutoff $c>0$, the limiting probability of $T_A>c$ is $\Pr(Z>c/(1+F))$. It exceeds $\Pr(Z>c)$ when $F>0$. At $F=0$ the calibration is asymptotic, not a claim of an exact finite-sample law. At $F=1$ the limiting scale is twice the reference scale. Monomorphic loci and constant population scores are outside these hypotheses.

## Depends on

- [Genotype frequencies of an inbred individual](../../../population-genetics/inbreeding-and-regular-systems-of-mating/genotype-frequencies-under-inbreeding.md), for the biallelic model
- [Case indicator](case-ind.md)
- [Number of cases in a genotype class among the first N subjects](case-count.md)
- [Number of controls in a genotype class among the first N subjects](control-count.md)
- [Cochran–Armitage statistic of the first N subjects](ca-stat.md)
- [Allelic test statistic](../../polygenic-scores/genomic-prediction-from-summary-statistics/allelic-stat.md)
- [Pooled allele frequency](../../polygenic-scores/genomic-prediction-from-summary-statistics/allele-freq.md)
- [Pooled genotype-score variance](../../polygenic-scores/genomic-prediction-from-summary-statistics/score-var.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [Survival function of the chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-survival.md)
- `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.IndepFun` and `MeasureTheory.TendstoInDistribution` for the sampling and convergence conventions

## Proof depends on

- [The trend and allelic statistics from the two group means](trend-and-allelic-statistics-from-group-means.md), for the displayed formulas and $T_A=\lambda_NT_C$ for every table
- [Consistency of the pooled allele frequency and score variance under inbreeding](consistency-of-the-pooled-variances-under-inbreeding.md), for $\lambda_N\to1+F$
- [Upper tails of a scaled chi-square law](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/upper-tail-of-a-scaled-chi-square-law.md), for the limiting rejection probability
- [Allele-count moment identities under inbreeding](allele-count-moment-identities-under-inbreeding.md)
- [Pearson's chi-squared statistic of a 2 × 2 table](../../polygenic-scores/genomic-prediction-from-summary-statistics/pearson2x2.md)
- [Allelic versus trend test](../../polygenic-scores/genomic-prediction-from-summary-statistics/allelic-stat-mul-hwe-var.md), for the finite-table identity under its positivity assumptions
- [The Cochran–Armitage trend test is asymptotically χ²₁](tendsto-in-distribution-ca-stat.md), for the iid null rather than fixed case and control totals
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Almost everywhere convergence implies convergence in measure for finite measures](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/almost-everywhere-convergence/tendsto-in-measure-of-tendsto-ae.md), for convergence of the random scale in probability
- [Slutsky's theorem (scalar-multiple form)](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)
- [A chi-square law has no atoms](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure-singleton.md)
- [Portmanteau theorem on preimages](../../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-inference-for-survival-estimators/tendsto-measure-real-preimage-of-tendsto.md)

## Expansion

The three steps of the proof have pages, listed first under Proof depends on: the finite tables with their zero conventions, the consistency of the two variances, and the upper tail of the scaled law. No further steps need pages.

## Sources

- The scaled null limit and its calibration consequences are derived here. The proof accompanies the change introducing this page. The finite-table identity and the iid trend limit are the separate results linked above.
- P. D. Sasieni, [*From genotypes to genes: doubling the sample size*](https://doi.org/10.2307/2533494), Biometrics 53 (1997), 1253–1261 (not read; unverified), for historical context only.
