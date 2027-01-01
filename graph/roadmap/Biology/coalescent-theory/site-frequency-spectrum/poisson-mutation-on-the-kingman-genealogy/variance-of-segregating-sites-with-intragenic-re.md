# Variance of the number of segregating sites with intragenic recombination

Take two samples on a chromosome $[0, 1)$ with [homogeneous recombination](../pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md) of total rate $R = \rho \ge 0$ and mutation rate $\theta$ for the whole chromosome, and let $T_x$ be the coalescence time at position $x$.

Under [the conditional Poisson process of mutations](mutation-placement-on-local-trees/conditional-poisson-mutations-on-local-trees.md), the number $S$ of segregating sites has a [mixed Poisson law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/mixed-poisson/poisson-mixture-real.md) with conditional distribution

$$S \mid \text{graph} \sim \operatorname{Poisson}\Bigl(\theta \int_0^1 T_x\, dx\Bigr).$$

The unconditional mean and variance of $S$ are $\mathbb{E}[S] = \theta$ and

$$\operatorname{Var}(S) = \theta + \theta^2 \int_0^1 \int_0^1 \operatorname{Cov}(T_x, T_y)\, dx\, dy.$$

For $R > 0$, the [covariance of the coalescence times at two loci](../../two-locus-coalescent/covariance-coalescence-times.md) separated by recombination rate $r$ is $f(r) = (r + 18)/(r^2 + 13 r + 18)$, and

$$\operatorname{Var}(S) = \theta + \frac{2\theta^2}{R^2} \int_0^R (R - r) f(r)\, dr.$$

For $R = 0$, $T_x = T \sim \operatorname{Exp}(1)$ for all $x$ and $\operatorname{Var}(S) = \theta + \theta^2$, which is also the limit as $R \to 0$. As $R \to \infty$, $\operatorname{Var}(S) \to \theta$.

## Depends on

- [Marked whole-chromosome ancestral recombination graph](../pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md)
- [Conditional Poisson process of mutations on the local trees](mutation-placement-on-local-trees/conditional-poisson-mutations-on-local-trees.md)
- [Mixed Poisson mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/mixed-poisson/poisson-mixture-real.md)
- [Two-locus covariance function](../../two-locus-coalescent/two-locus-cov.md)

## Proof depends on

- [Finitely many breakpoints and a jointly measurable local-tree field](../pairwise-differences-under-poisson-mutation/finitely-many-breakpoints-and-a-jointly-measurab.md)
- [Continuum ARG (homogeneous recombination): finite-locus marginals and two-point law](../../two-locus-coalescent/continuum-arg-homogeneous-rho-dx-finite-locus-ma.md)
- [Covariance of the coalescence times, path form](../../two-locus-coalescent/covariance-coalescence-times.md)
- [Moments of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-pow-exp-measure.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Mean of a mixed Poisson law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/mixed-poisson/has-sum-mul-poisson-mixture-real.md)
- [Law of total variance in residual form](../../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/reliability-and-generalizability/variance-eq-variance-cond-exp-add-varian.md)
- [Variance decomposition of a mixed Poisson law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/mixed-poisson/variance-poisson-mixture.md)
- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Fubini's theorem on a triangle](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/integral-mul-integral-swap.md)
- [Conditional Poisson law of the segregating-site count without recombination](has-cond-distrib-seg-sites-of-mutation.md)
- [Variance of the segregating-site count without recombination](variance-seg-sites-of-mutation.md)
- [Two-locus covariance under complete linkage](../../two-locus-coalescent/two-locus-cov-zero.md)
- [Positivity of the two-locus covariance](../../two-locus-coalescent/two-locus-cov-pos.md)
- [Two-locus covariance is at most one](../../two-locus-coalescent/two-locus-cov-le-one.md)
- [Two-locus covariance vanishes under free recombination](../../two-locus-coalescent/tendsto-two-locus-cov-at-top.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

1. The mixed Poisson law of $S$ with mixing variable $\theta \int_0^1 T_x\,dx$.
2. Joint measurability of $(x, \omega) \mapsto T_x(\omega)$, the bound $\mathbb{E} \int_0^1 T_x^2\,dx < \infty$ and the double-integral variance formula.
3. The covariance kernel $\operatorname{Cov}(T_x, T_y) = f(R\lvert x - y\rvert)$ and the single-integral variance formula for $R > 0$.
4. The case $R = 0$ stated separately, and the limits $R \to 0$ and $R \to \infty$.

## Sources

- R. R. Hudson, Properties of a neutral allele model with intragenic recombination, *Theor. Popul. Biol.* 23 (1983), 183–201, <https://pubmed.ncbi.nlm.nih.gov/6612631/> (variance of the number of segregating sites).
