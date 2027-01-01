# Calibration of inferential claims in population genetics

The examples below distinguish three ways to calibrate tests and intervals: conditioning on an observed count, standardizing a statistic and simulating its null distribution.

**Exact conditional calibration.** Under the Ewens sampling formula with mutation parameter $\theta>0$, let $K$ count the distinct alleles in a sample of $n$ genes. Given $K$, the [law of the allelic partition](../ewens-watterson-test/ewens-cond-prob-eq.md) is independent of $\theta$. For any real statistic of that partition, including [sample homozygosity](../ewens-watterson-test/homozygosity.md), the [conditional upper-tail p-value](../ewens-watterson-test/cond-upper-pvalue.md) $p$ includes ties. Its [conditional validity](../ewens-watterson-test/sum-cond-upper-pvalue-le-cond.md) means that for every attainable allele count $k$ and every $t\ge 0$,

$$P_\theta(p\le t\mid K=k)\le t.$$

Watterson (1978, Abstract) tabulates significance points and moments of the homozygosity under neutrality.

**Standardization.** Let $\xi_i$ count the sites at which $i$ of the $n$ sampled sequences carry the derived allele. For real weights $w_i$ summing to zero, the [general linear neutrality test](../linear-and-optimal-neutrality-tests/general-linear-neutrality-tests-and-weight-consistent-scaling.md) divides $U=\sum_{i=1}^{n-1} i w_i\xi_i$ by its model standard deviation. If the counts are integrable with $E[\xi_i]=a/i$ for a common constant $a$ and $1\le i<n$, and $U$ has finite positive variance, the test has [mean zero](../linear-and-optimal-neutrality-tests/integral-linear-neutrality-test.md) and [variance one](../linear-and-optimal-neutrality-tests/variance-linear-neutrality-test.md).

In the [Kingman model for the variance of $U$](../../coalescent-theory/site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/variance-theta-weighted-kingman.md), the variance involves $\theta$ and $\theta^2$. In the plug-in test these are replaced by estimators based on the number of segregating sites (Achaz 2009, text following Equation 1). For the resulting statistic $T$, $E[T]\approx 0$ and $\mathrm{Var}[T]\approx 1$ are approximations, not exact guarantees.

**Fixed samples and normal limits.** Write [Tajima's $D$](tajima-d.md) as $N/\sqrt V$, where $N=\pi-S/a_1$, $V=e_1 S+e_2 S(S-1)$, $\pi$ is the mean number of pairwise differences, $S$ counts segregating sites and $a_1,e_1,e_2$ are Tajima's constants for $n$ genes. Use $x/0=0$ for all real $x$ and $\sqrt x=0$ for $x\le 0$. A [two-outcome example](../mean-and-asymptotic-normality-of-tajima-s-d/exists-integral-tajima-d-ne.md) for $n=4$, not the neutral coalescent, has $E[N]=0$ but $E[D]>0$.

For fixed $n\ge 4$, suppose $S\in\{0\}\cup[1,\infty)$ and $|N|\le \beta S$ both hold almost surely for a fixed real $\beta$. Then $D$ [has no nondegenerate Gaussian law](../mean-and-asymptotic-normality-of-tajima-s-d/not-has-law-tajima-d-gaussian-real.md). This fixed-sample result does not exclude a [normal limit](../mean-and-asymptotic-normality-of-tajima-s-d/tendsto-in-distribution-tajima-d-gaussia.md) along a sequence. On one probability space, let sample $j$ have deterministic size $n_j$, almost everywhere measurable count $S_j$, numerator $N_j$, variance estimate $V_j$ and statistic $D_j$. Then $D_j$ converges in distribution to a standard normal if, for some deterministic scales $r_j>0$ and variance $\sigma^2>0$, the following limits hold in distribution and in probability, respectively:

$$r_j N_j\xrightarrow{d}\mathcal N(0,\sigma^2),\qquad r_j^2 V_j\xrightarrow{P}\sigma^2.$$

**Simulation.** Empirical calibration uses simulation, as for the [Poisson likelihood of the joint site-frequency spectrum](../../population-genetics/diffusion-theory/poisson-random-field-model/expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md), which is a composite likelihood under linkage, so that its variances and critical values come from simulations incorporating linkage (Gutenkunst, Hernandez, Williamson and Bustamante 2009, Methods).

For a fixed real cutoff $x$, suppose $B\ge 1$ simulated values of a real test statistic are independent with common null distribution function $F$. Their [empirical distribution function](../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/emp-cdf.md) $F_B$ satisfies the [pointwise Monte Carlo error bound](../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/abs-emp-cdf-sub-le.md) for every $\varepsilon>0$:

$$P\bigl(|F_B(x)-F(x)|>\varepsilon\bigr)\le 2\exp(-2B\varepsilon^2).$$

The independence assumption concerns the simulated values, not the sites within a sample. The cutoff in this bound is fixed, not estimated from those same values.

## Depends on

- [Sample homozygosity of an allelic partition](../ewens-watterson-test/homozygosity.md)
- [The number of alleles is sufficient for the mutation parameter](../ewens-watterson-test/ewens-cond-prob-eq.md)
- [Conditional upper-tail p-value of the Ewens–Watterson test](../ewens-watterson-test/cond-upper-pvalue.md)
- [Conditional validity of the Ewens–Watterson test](../ewens-watterson-test/sum-cond-upper-pvalue-le-cond.md)
- [General linear neutrality tests and weight-consistent scaling](../linear-and-optimal-neutrality-tests/general-linear-neutrality-tests-and-weight-consistent-scaling.md)
- [Linear neutrality tests are centred](../linear-and-optimal-neutrality-tests/integral-linear-neutrality-test.md)
- [Linear neutrality tests have variance one](../linear-and-optimal-neutrality-tests/variance-linear-neutrality-test.md)
- [Variance of a weighted SFS estimator](../../coalescent-theory/site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/variance-theta-weighted-kingman.md)
- [Tajima's D](tajima-d.md)
- [Tajima's D can have positive mean while its numerator has mean zero](../mean-and-asymptotic-normality-of-tajima-s-d/exists-integral-tajima-d-ne.md)
- [Bounded Tajima statistics exclude nondegenerate Gaussian laws](../mean-and-asymptotic-normality-of-tajima-s-d/not-has-law-tajima-d-gaussian-real.md)
- [Sufficient conditions for asymptotic normality of Tajima's D](../mean-and-asymptotic-normality-of-tajima-s-d/tendsto-in-distribution-tajima-d-gaussia.md)
- [Expected joint allele-frequency spectrum and its Poisson likelihood](../../population-genetics/diffusion-theory/poisson-random-field-model/expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md)
- [Empirical distribution function of a finite sample](../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/emp-cdf.md)
- [Pointwise Hoeffding bound for the empirical distribution function](../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/abs-emp-cdf-sub-le.md)

## Expansion

1. For the plug-in test, specify the estimators of $\theta$ and $\theta^2$ from $S$ and the convention when the estimated variance vanishes. Under a specified neutral sampling regime, quantify $|E[T]|$ and $|\mathrm{Var}[T]-1|$ and identify conditions under which they tend to zero.
2. For the joint spectrum, specify the linked null model, the parameter estimate and the test statistic based on the composite likelihood. For $B$ independent simulations, quantify the Monte Carlo error of the estimated sampling variance and of the rejection probability at a simulated critical value, including the rule for ties.

## Sources

- G. A. Watterson, The homozygosity test of neutrality, Genetics 88 (1978), 405–417, Abstract. <https://doi.org/10.1093/genetics/88.2.405>
- G. Achaz, Frequency spectrum neutrality tests: one for all and all for one, Genetics 183 (2009), 249–258, Equation 1 and the following text. <https://doi.org/10.1534/genetics.109.104042>
- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genet. 5 (2009), e1000695, Methods (Likelihood-based inference). <https://doi.org/10.1371/journal.pgen.1000695>
