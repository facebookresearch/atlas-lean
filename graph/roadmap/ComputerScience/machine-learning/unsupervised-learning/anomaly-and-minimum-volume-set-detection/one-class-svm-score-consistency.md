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
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Risk bounds and classification with a fixed Gaussian kernel penalty](fixed-penalty-gaussian-risk-bounds.md): the excess-risk inequality of Lemma 7 and the hinge minimizer in (64) for positive labels (§8.1).

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–821 (standing assumptions and Theorem 3), Lemma 7 and Theorem 8, p. 823, p. 824 (bandwidth), equation (64), p. 846, and §8.1, p. 849.
