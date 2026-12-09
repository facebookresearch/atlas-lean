# Broad-sense heritability from one-way ANOVA of clonal groups

This is a sample estimator of a population variance fraction. Consider one quantitative trait, such as plant height at a fixed age in a specified environment. The observation unit is one plant; its group is its genotype. Fit the one-way random-intercept interpretation $Y_{ij}=\mu+G_i+e_{ij}$, with centered, independent genotype effects of variance $\sigma_g^2$ and centered, independent residuals of variance $\sigma_e^2$, independent of the genotype effects. Shared environmental effects within a group are not part of this model.

The population target, for $\sigma_g^2+\sigma_e^2>0$, is the [intraclass correlation](../../../../Probability/linear-models-multivariate/random-intercept-models-and-the-design-effect/icc.md) $H^2=\sigma_g^2/(\sigma_g^2+\sigma_e^2)$. It concerns individual phenotypes, not averages of replicate plants. If there is no phenotypic variance, there is no variance fraction to interpret.

**Estimator.** Observe $a\ge2$ genotypes with fixed group sizes $n_i\ge2$, real measurements $y_{ij}$ and total size $N=\sum_i n_i$. Let $B$ be the [between-group sum of squares](../../../../Probability/linear-models-multivariate/cochran-s-theorem/analysis-of-variance/sum-sq-between.md) divided by $a-1$, and $W$ the [within-group sum of squares](../../../../Probability/linear-models-multivariate/cochran-s-theorem/analysis-of-variance/sum-sq-within.md) divided by $N-a$. Put

$$
n_0=\frac{N-\sum_i n_i^2/N}{a-1}.
$$

When $B+(n_0-1)W>0$, the untruncated ANOVA estimate for an individual plant is

$$
\widehat H^2=\frac{B-W}{B+(n_0-1)W}.
$$

With equal group sizes $n_i=n$, use $n_0=n$. A negative estimate when $B<W$ is not a negative population variance. If all measurements are identical, both mean squares are zero and the estimate is undefined, not evidence that $H^2=0$.

## Depends on

- [Intraclass correlation](../../../../Probability/linear-models-multivariate/random-intercept-models-and-the-design-effect/icc.md), restricted to positive total variance for the population interpretation.
- [Between-group sum of squares](../../../../Probability/linear-models-multivariate/cochran-s-theorem/analysis-of-variance/sum-sq-between.md).
- [Within-group sum of squares](../../../../Probability/linear-models-multivariate/cochran-s-theorem/analysis-of-variance/sum-sq-within.md).

## Proof depends on

None. The statistic is defined from the observed means and group sizes; this definition makes no claim of unbiasedness or consistency for their ratio.

## Sources

- C. M. Lessells and P. T. Boag, [“Unrepeatable Repeatabilities: A Common Mistake”](https://doi.org/10.2307/4087240), *The Auk* 104 (1987), 116–121: p. 116, equations (2)–(5) (variance-component ratio, the two estimated components and the unequal-size coefficient), p. 117 (negative sample estimates), and p. 121, equation (A2.5) (equivalent ratio when the within-group mean square is nonzero). The interpretation as heritability here assumes the between-group component is genetic.
- S. R. Searle, [“Matrix Methods in Components of Variance and Covariance Analysis”](https://doi.org/10.1214/aoms/1177728180), *Annals of Mathematical Statistics* 27 (1956), 737–748, §1, p. 737, equations (1)–(2), for the unequal-size one-way model and ANOVA component estimates.
