# Excess risk on the density level disagreement set

Let $Q,\mu$ be probability measures on a measurable space $X$, with $dQ=h\,d\mu$ for a
measurable $h:X\to[0,\infty)$. Fix $\rho>0$ and put $s=1/(1+\rho)$ and $P=Q\ominus_s\mu$.
Write $P_X$ for the first marginal and $\eta(x)=P(y=1\mid x)$ for a version of the posterior.
For any measurable $f:X\to\mathbb R$, let $E_f=\{f>0\}\mathbin{\triangle}\{h>\rho\}$.
Then

$$
R_P(f)-R_P^*=\int_{E_f}|2\eta(x)-1|\,dP_X(x).
$$

## Depends on

- [Symmetric difference error for density level detection](density-level-detection-error.md)
- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)

## Proof depends on

- [Marginal and posterior of the labelled mixture](labelled-mixture-posterior.md)
- [The Bayes threshold recovers the density level set](bayes-threshold-for-density-level-detection.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Bayes-risk formula](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-eq-lintegr.md)

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Corollary 3 and equation (1) in the proof of Theorem 4, p. 215, also used in the proof of Theorem 10(i), p. 218.
