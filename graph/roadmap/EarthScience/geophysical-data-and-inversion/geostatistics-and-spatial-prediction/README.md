# Geostatistics and spatial prediction

A coordinate tells you where a sample was taken. It does not tell you how much ground it represents, which neighbors are informative, or what uncertainty to attach to a prediction. Work through these questions for one property, such as concentration per unit volume, in a fixed region.

## Reading order

1. **Describe the measurement.** Start with [spatial support of an observation](observation-support.md). Mark samples and target on the same coordinate system, record their footprints, and draw the lag vectors. The [surveying route](../coordinates-mapping-and-surveying/README.md) covers coordinate conventions if you need them.
2. **Choose a model of dependence.** Read [spatial covariance and admissible semivariograms](spatial-covariance-and-semivariograms.md). Make the two directional lag bins in its example. Decide what information you lose if you pool them and why nonnegative bin values alone cannot certify a model.
3. **Separate the two kriging conditions.** Use the derivation below with the [common-mean theorem](../ordinary-kriging-unbiased.md) and the [variance-difference identity](../../../Probability/not-yet-classified/part-09/kriging-variance/kriging-variance-difference.md). One condition tells you which predictors are eligible. The other ranks them for a specified target and covariance.
4. **Change the target.** Read [covariances for a block prediction target](block-target-covariances.md), then solve the two-observation example below, first for a point and then for a two-site mean.

## Measurements and lag structure

- [Spatial support of an observation](observation-support.md)
- [Is Observation Support](is-observation-support.md)
- [Supported Value](supported-value.md)
- [Spatial Support](spatial-support.md)
- [Spatial covariance and admissible semivariograms](spatial-covariance-and-semivariograms.md)

## Deriving ordinary kriging

Let $X=(X_1,\ldots,X_n)^{\mathsf T}$, $n\geq1$, be observations and $T$ the target, all real, square-integrable, with the same unknown constant expectation $m$. For a deterministic linear predictor $\widehat T=w^{\mathsf T}X$, its mean error is $m(\mathbf{1}^{\mathsf T}w-1)$. Thus unbiasedness **for every constant mean**, not just for $m=0$, is equivalent to $\mathbf{1}^{\mathsf T}w=1$. No covariance equation or sign restriction on $w$ is needed for this step.

Set $K_{ij}=\operatorname{Cov}(X_i,X_j)$, $c_i=\operatorname{Cov}(X_i,T)$ and $\sigma_T^2=\operatorname{Var}(T)$. These must be the blocks of a symmetric positive semidefinite joint covariance. The [variance of a linear combination](../../../Biology/statistical-genetics/ld-score-regression-and-summary-statistics/ld-score-regression/variance-fun-sum-mul-eq.md) gives

$$
V(w)=\operatorname{Var}(w^{\mathsf T}X-T)=w^{\mathsf T}Kw-2w^{\mathsf T}c+\sigma_T^2.
$$

For eligible weights this is also the mean squared error. Differentiate $V(w)+2\lambda(\mathbf{1}^{\mathsf T}w-1)$ with respect to $w$ and $\lambda$. The result is the ordinary-kriging system

$$
Kw+\lambda\mathbf{1}=c,\qquad \mathbf{1}^{\mathsf T}w=1.
$$

Why is a solution a minimum? If $v$ is another eligible vector, $d=v-w$ sums to zero. The cross term in $V(v)-V(w)$ is $2d^{\mathsf T}(Kw-c)=-2\lambda d^{\mathsf T}\mathbf 1=0$. The difference is $d^{\mathsf T}Kd\geq0$. This is [optimality](../../../Probability/not-yet-classified/part-09/kriging-variance/kriging-error-variance-le.md) among **linear unbiased** predictors under this covariance, not among all prediction rules. Positive definite $K$ gives [unique weights](../../../Probability/not-yet-classified/part-09/kriging-variance/kriging-weights-unique.md); with singular $K$ the identity still applies to a solution, but different weights may tie.

## From a point to a block

- [Covariances for a block prediction target](block-target-covariances.md)

## Worked capstone: two observations, one target

Suppose two point observations have $K=I_2$, the target variance is $1$, and $c=(3/4,1/4)^{\mathsf T}$. The inputs describe three sites, not a fitted covariance function on an entire landscape. The model specifies stronger covariance with the first observation; no distances or isotropy assumption are needed.

**Check the model first.** In the order $X_1,X_2,T$, the leading block is $I_2$ and the Schur complement is $1-(3/4)^2-(1/4)^2=3/8>0$. Concretely the joint quadratic form at $(u,v,t)$ is

$$
(u+3t/4)^2+(v+t/4)^2+(3/8)t^2.
$$

It is positive for every nonzero vector. This certifies the proposed finite joint covariance, not the suitability of any model for real measurements.

**Compare all eligible weights.** Write $w=(a,1-a)$, with $a$ any real number. Both $(1/2,1/2)$ and $(3/4,1/4)$ preserve the unknown mean. For this target their variances follow from the same expression:

$$
V(a)=1+a^2+(1-a)^2-2\bigl(3a/4+(1-a)/4\bigr)
=2(a-3/4)^2+3/8.
$$

Equal weights give $1/2$; $a=3/4$ gives $3/8$, the unique constrained minimum. The extra $1/8$ is the cost of equal weighting under this model. For observed values $X_1=2$, $X_2=6$, the two point predictions are $4$ and $3$. Neither number reveals the actual prediction error at the unobserved point.

**Change support, not the field.** Let a discrete block give equal fractions to the original target and the second observed site: $T_B=(T+X_2)/2$. Then $c_B=(3/8,5/8)^{\mathsf T}$ and $\sigma_B^2=(1+1+2\cdot1/4)/4=5/8$. Since $c_B$ sums to one, the system has $w_B=c_B$, $\lambda=0$. The block prediction is $9/2$ and its error variance is $5/8-(3/8)^2-(5/8)^2=3/32$. As a check, its error is exactly half the optimal point-prediction error, so its variance is a quarter as large. This identity uses the noise-free inclusion of $X_2$ in this particular target; it is not a universal block-to-point ratio.

**Change the model, not the support.** Return to the original point. Swap the two entries of $c$, keeping $K$ and $\sigma_T^2$ fixed. Relabeling the observations preserves admissibility. The new minimum is at $a=1/4$, with variance $3/8$. The old weights still reproduce constants but now have variance $7/8$, worse than equal weights at $1/2$. Model checks on held-out locations can test predictive performance; the kriging variance itself is not a measured error or a guarantee of interval coverage.

## Sources

- [*Kriging with Constraints*](https://geostatisticslessons.com/lessons/krigingconstraints), “Best Local Estimate,” “Lagrange Formalism,” and “Ordinary Kriging,” especially the discussion of Figure 1.
- D. G. Rossiter, [*An introduction to applied geostatistics*, Lecture 5](https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf), “Topic: Block Kriging.” The numerical comparison above is a worked specialization, not field data from either source.
