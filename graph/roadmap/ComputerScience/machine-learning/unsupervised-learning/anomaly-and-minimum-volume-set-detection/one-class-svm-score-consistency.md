# Convergence of the one-class SVM score in $L^2$

Let $X_1,X_2,\ldots$ be independent with common law $P$ on $\mathbb R^d$,
$d\ge 1$. Suppose $P$ has compact support and a bounded Lebesgue density
$\rho$. Fix $\lambda>0$ and write $\rho_\lambda$ for the truncated density.
Assume its translation modulus satisfies

$$
\lim_{h\downarrow 0}\omega(\rho_\lambda,h)=0.
$$

For any well-calibrated bandwidth sequence $(\sigma_n)_{n\ge1}$, the
Gaussian one-class SVM scores with penalty $\lambda$ satisfy

$$
\left\|\widehat f_{n,\sigma_n}-\rho_\lambda\right\|_{L^2(\mathbb R^d,dx)}
\longrightarrow 0\quad\text{in probability as } n\to\infty.
$$

## Depends on

- [Gaussian one-class SVM score](gaussian-one-class-svm-score.md)
- [Calibrated bandwidth for a one-class SVM](calibrated-one-class-svm-bandwidth.md)
- [Truncated density for a one-class SVM](one-class-svm-truncated-density.md)
- [Translation modulus in $L^1$](l1-translation-modulus.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Inclusion of the Gaussian kernel space in $L^2$](gaussian-rkhs-inclusion-in-l2.md)
- [Population minimizer for positive-label hinge loss](positive-label-hinge-minimizer.md)
- [Excess hinge risk controls the one-class score error](one-class-excess-hinge-risk.md)

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–821 (standing assumptions and Theorem 3), Lemma 7 and Theorem 8, p. 823, p. 824 (bandwidth), Lemma 11(1), equation (13), p. 825, equation (64), p. 846, and §8.1, p. 849.
