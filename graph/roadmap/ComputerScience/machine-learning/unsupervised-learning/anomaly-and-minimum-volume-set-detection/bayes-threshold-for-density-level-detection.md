# The Bayes threshold recovers the density level set

Let $Q,\mu$ be probability measures on a measurable space $X$ with $dQ=h\,d\mu$ for a
measurable $h:X\to[0,\infty)$. Fix $\rho>0$, put $s=1/(1+\rho)$ and take
$P=Q\ominus_s\mu$. For any version $\eta(x)=P(y=1\mid x)$,

$$
\mu\big(\{\eta>1/2\}\mathbin{\triangle}\{h>\rho\}\big)=0.
$$

Here the binary Bayes rule predicts $1$ when $\eta(x)>1/2$ and $-1$ otherwise.

## Depends on

- [Symmetric difference error for density level detection](density-level-detection-error.md)
- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)

## Proof depends on

- [Marginal and posterior of the labelled mixture](labelled-mixture-posterior.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Corollary 3, p. 215, with the sign convention on p. 214 and the Bayes rule in the proof of Proposition 5, p. 216.
