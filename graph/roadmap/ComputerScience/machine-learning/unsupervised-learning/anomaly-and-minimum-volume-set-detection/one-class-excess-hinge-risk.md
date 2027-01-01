# Excess hinge risk controls the one-class score error

Let $P$ be a compactly supported probability law on $\mathbb R^d$, $d\ge 1$,
with Lebesgue density $\rho$. Fix $\lambda>0$ and let $\rho_\lambda$ be the
truncated density. Let $R_0$ be the positive-label population hinge risk with
penalty $\lambda\int f(x)^2\,dx$, and $R_0^*$ its infimum over measurable
real functions. For every measurable $f:\mathbb R^d\to\mathbb R$,

$$
\int_{\mathbb R^d}|f(x)-\rho_\lambda(x)|^2\,dx
\le \frac{R_0(f)-R_0^*}{\lambda}.
$$

Both integrals use Lebesgue measure. The inequality allows infinite risk
and infinite squared error; the infimum $R_0^*$ is finite.

## Depends on

- [Calibrated bandwidth for a one-class SVM](calibrated-one-class-svm-bandwidth.md): the population risk and its infimum, not the calibration condition.
- [Truncated density for a one-class SVM](one-class-svm-truncated-density.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Population minimizer for positive-label hinge loss](positive-label-hinge-minimizer.md)
- The pointwise quadratic lower bound of Vert and Vert, Lemma 25, equation (52), for hinge loss with positive labels.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–820 (setting and extended risk), Lemma 7, p. 823, Lemma 25 and Theorem 26(3), pp. 840–842, and §8.1, p. 849 (one-class specialization).
