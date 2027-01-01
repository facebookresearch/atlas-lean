# Marginal and posterior of the labelled mixture

Let $Q,\mu$ be probability measures on a measurable space $X$, with $dQ=h\,d\mu$ for a
measurable $h:X\to[0,\infty)$. For $0<s<1$ take $P=Q\ominus_s\mu$. Write $P_X$ for its
first marginal and $\eta(x)=P(y=1\mid x)$ for a version of the conditional positive-label
probability. Then

$$
P_X=sQ+(1-s)\mu,\qquad
\eta(x)=\frac{s h(x)}{s h(x)+1-s}\quad\text{for }P_X\text{-almost every }x.
$$

The measures $P_X$ and $\mu$ have the same null sets.

## Depends on

- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Uniqueness of the conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Proposition 2 and the observation following its proof, p. 214; Appendix A, Definition 16 and Corollary 19, pp. 228–229.
