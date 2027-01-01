# Identifiability and near-coincident rates in finite exponential mixtures

Let $0<T_1<\cdots<T_k$ and $w_i\in\mathbb R$.
If $\sum_i w_i e^{-T_i d}=0$ on a nonempty open interval, then every
$w_i=0$. Thus a finite exponential sum with distinct positive rates and
nonzero coefficients determines those rates and coefficients, up to
permutation. This applies to an admixture-decay curve only when the
finite-mixture representation is itself a stated model hypothesis.
It does not prove that every migration history has that form.

Nevertheless, for $0<\varepsilon\le1/2$,

$$\sup_{d\ge0}\left|\tfrac12e^{-(1-\varepsilon)d}
 +\tfrac12e^{-(1+\varepsilon)d}-e^{-d}\right|\le2\varepsilon^2.$$

The two-atom probability measure
$\mu_\varepsilon=(\delta_{1-\varepsilon}+\delta_{1+\varepsilon})/2$
and the one-atom measure $\mu_0=\delta_1$ have total-variation distance
$\sup_A|\mu_\varepsilon(A)-\mu_0(A)|=1$, although their Laplace curves
converge uniformly. Hence inversion is not continuous into total variation
at a coalescing-rate model and arbitrarily small curve errors cannot
reliably distinguish one pulse from two. This is not a claim of
instability in every parameter metric: their Wasserstein-1 distance is
$\varepsilon$, which does tend to zero.

## Depends on

- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Wasserstein distance](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md), for the exponent $1$

## Background

- [Single-pulse exponential ancestry covariance](poisson-switch-markov-model-of-local-ancestry-al.md)

## Proof depends on

- [Sharp support separation for two exponential records on a grid](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sharp-support-separation-for-two-exponential-records-on-a-grid.md), for the uniqueness: a nonempty open interval contains $2k$ equally spaced points
- [Mixtures of exponentials with disjoint rates and close Laplace transforms](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/mixtures-of-exponentials-with-disjoint-rates-and-close-laplace-transforms.md), the case $n=2$, for the bound
- [Wasserstein distance as an infimum over couplings](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md), for the distance $\varepsilon$: the product is the only coupling with a point mass

## Expansion

The uniqueness, the bound and the Wasserstein distance follow from the pages under Proof depends on. The page stays marked as not ready because its results are derived here and have no Lean proof. A further expansion says how many pulses can be told apart from a decay curve that is known up to a given error. It needs a model of the measurement error, which has to be taken from a source on the dating of admixture.

## Related topics

- [Exponential sample complexity of inferring structured population histories from coalescence times](../f-statistics/coalescence-times-f-statistics-and-pca/identifiability-of-structured-population-histories/exponential-sample-complexity-of-inferring-structured-population-histories.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Sources

- P. Moorjani et al., *The history of African gene flow into Southern Europeans, Levantines, and Jews*, PLoS Genetics 7 (2011), e1001373, <https://doi.org/10.1371/journal.pgen.1001373>, Results, p. 4, reports unreliable fitting of multiple exponentials to noisy data. The uniqueness theorem, explicit bound and topology distinction are derived here.
