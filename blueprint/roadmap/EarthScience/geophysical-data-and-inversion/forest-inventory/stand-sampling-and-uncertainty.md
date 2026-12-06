# From sampled plots to a stand inventory

A crew visited four plots. What justifies a statement about all the ground it did not visit? The answer is the mechanism that selected those plots. A stand is a mapped management unit; the target here is the total basal area of its eligible live stems on the inventory date divided by its **known** horizontal area.

## Choose the sampling unit

Use a finite frame of $N$ equal-area cells that partition the stand without gaps. The sampling units are the cells, not their individual trees. Fix the stem protocol before drawing cells. Under **simple random sampling without replacement**, draw $n$ distinct cells, with every subset of size $n$ equally likely. Measure the [plot density](plot-basal-area-density.md) in each selected cell.

Use the existing [unbiased sample mean](../../../Probability/statistical-estimation/finite-population-survey-sampling/rand-exp-sample-mean.md) with $y_i$ equal to cell $i$'s basal area per hectare. Its [sampling variance](../../../Probability/statistical-estimation/finite-population-survey-sampling/rand-exp-sq-sample-mean-sub-pop-mean.md) uses the variation **between cells** and the finite-population correction. For $2\le n\le N$, estimate the standard error by

$$
\widehat{\mathrm{SE}}(\bar y)=\sqrt{(1-n/N)s^2/n},
$$

where $s^2$ is the sample variance of the cell densities with divisor $n-1$. A census has no sampling error, even if its diameter tape is faulty. With one sampled cell in a noncensus stratum, its between-cell variance cannot be estimated this way. Counting its stems as independent replicate plots does not repair that.

## Map strata before sampling

Suppose the equal-area cells are grouped into nonoverlapping, exhaustive strata, for example young and mature forest mapped **before** the draw. Select a separate simple random sample without replacement in each, independently across strata. For stratum $h$, record population count $N_h$, sample count $n_h$, mapped stand area $A_h$, sample mean density $\bar y_h$ and sample variance $s_h^2$. With all mapped stratum areas positive, let $W_h=A_h/\sum_k A_k$.

The stratified estimate of stand density and its estimated sampling variance are

$$
\hat b=\sum_h W_h\bar y_h,
\qquad \widehat V(\hat b)=\sum_h W_h^2(1-n_h/N_h)s_h^2/n_h.
$$

The point estimate needs at least one sampled cell per stratum. In the displayed variance formula use at least two in each; a fully enumerated stratum contributes zero design variance without estimating one. The standard error is the square root of the estimated variance, in m²/ha. The weights describe the **stand**, not the crew's allocation. Two samples from each stratum do not make their land areas equal.

For a different probability design with known positive [plot inclusion probabilities](../../../Probability/statistical-estimation/finite-population-survey-sampling/inclusion-probability.md), apply the [Horvitz–Thompson total](../../../Probability/statistical-estimation/finite-population-survey-sampling/horvitz-thompson-total.md) to plot totals in m². Its [unbiasedness result](../../../Probability/statistical-estimation/finite-population-survey-sampling/integral-horvitz-thompson-total.md) applies under those hypotheses, not because the sampled footprint is large. Roadside convenience plots or replacing an inaccessible draw by its nearest accessible neighbor do not preserve the stated random design. Flag missing plots and report the altered coverage rather than entering zero or reporting the planned standard error unchanged.

## Depends on

- [Basal area per hectare on measured ground](plot-basal-area-density.md)
- [Inclusion probability](../../../Probability/statistical-estimation/finite-population-survey-sampling/inclusion-probability.md)
- [Horvitz–Thompson total](../../../Probability/statistical-estimation/finite-population-survey-sampling/horvitz-thompson-total.md)

## Proof depends on

- [Unbiased sample mean](../../../Probability/statistical-estimation/finite-population-survey-sampling/rand-exp-sample-mean.md)
- [Variance of the sample mean](../../../Probability/statistical-estimation/finite-population-survey-sampling/rand-exp-sq-sample-mean-sub-pop-mean.md)
- [Unbiasedness of the Horvitz–Thompson total](../../../Probability/statistical-estimation/finite-population-survey-sampling/integral-horvitz-thompson-total.md)
- [Variance of the stratified mean estimator](../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/variance-of-the-stratified-mean-estimator.md)

## Sources

- Penn State, STAT 506, [Lesson 1 §1.3, properties of the sample mean under simple random sampling, including the estimated variance](https://online.stat.psu.edu/stat506/Lesson01); [Lesson 6 §6.1, “How to Use Stratified Sampling,” “Estimating the Population Total,” and Example 6.1](https://online.stat.psu.edu/stat506/Lesson06). Apply their finite units to equal-area forest cells and their independence assumption to the stratum draws.
- Penn State, STAT 506, [Lesson 3 §3.3, Definition 3.2](https://online.stat.psu.edu/stat506/Lesson03), for weighting distinct sampled units by inverse inclusion probability. This is not weighting plot densities by their physical areas.
- DuPlissis et al., [*Woodland Stewardship*, ch. 2, “Stand Measurements”](https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/), for selecting plots rather than choosing convenient or apparently average parts of the stand.
