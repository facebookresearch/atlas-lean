# Density level and classification noise exponents agree

Take probability measures $Q,\mu$ on a measurable space $X$ and a measurable density
$h:X\to[0,\infty)$ with $dQ=h\,d\mu$. For $\rho>0$, put $s=1/(1+\rho)$ and
$P=Q\ominus_s\mu$. Let $P_X$ be the first marginal and $\eta(x)=P(y=1\mid x)$.

For each $0<q\le\infty$, $h$ has $\rho$-exponent $q$ if and only if $P$ has Tsybakov
noise exponent $q$: there are constants $C>0$ and $0<t_0<1$ such that

$$
P_X\{x:|2\eta(x)-1|\le t\}\le C t^q\qquad(0<t<t_0).
$$

As in the density condition, $t^\infty=0$ for $0<t<1$.

## Depends on

- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Density exponent at a level](density-level-exponent.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)

## Proof depends on

- [Marginal and posterior of the labelled mixture](labelled-mixture-posterior.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Proposition 9, (4), pp. 217–218, and Appendix B, pp. 229–230.
