# Population minimizer for positive-label hinge loss

Let $P$ be a compactly supported probability law on $\mathbb R^d$, $d\ge 1$,
with Lebesgue density $\rho$, and fix $\lambda>0$. Write $R_0$ for the
population hinge risk with all labels equal to $+1$ and penalty
$\lambda\int f(x)^2\,dx$, as in the bandwidth criterion. The truncated
density $\rho_\lambda(x)=\min\{\rho(x)/(2\lambda),1\}$ is measurable and
attains the minimum:

$$
R_0(\rho_\lambda)=R_0^*
=\inf_{f:\mathbb R^d\to\mathbb R\ \mathrm{measurable}}R_0(f).
$$

## Depends on

- [Calibrated bandwidth for a one-class SVM](calibrated-one-class-svm-bandwidth.md): the population risk and its infimum, not the calibration condition.
- [Truncated density for a one-class SVM](one-class-svm-truncated-density.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- The pointwise minimization criterion of Vert and Vert, Lemma 1, including zero density, and the hinge minimizer in (64) for positive density with conditional positive-label probability one.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–820 (setting, risk and Lemma 1), equation (7), p. 823, Theorem 26(1–2), pp. 841–842, equation (64), p. 846, and §8.1, p. 849 (positive labels).
