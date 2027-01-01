# Excess-mass consistency of one-class SVM level sets

Let $X_1,X_2,\ldots$ be independent observations from a compactly supported
probability law $P$ on $\mathbb R^d$, $d\ge 1$, with bounded Lebesgue density
$\rho$. Fix $\lambda>0$ and a level $0<\mu<2\lambda<\sup_x\rho(x)$.
Suppose $\omega(\rho_\lambda,h)\to0$ as $h\downarrow0$ for the truncated
density $\rho_\lambda$ and its $L^1$ translation modulus.

For a well-calibrated bandwidth sequence $(\sigma_n)_{n\ge1}$, form the
Gaussian one-class SVM scores with penalty $\lambda$. The target and
estimated regions are

$$
C_\mu=\{x\in\mathbb R^d:\rho(x)\ge\mu\},\qquad
\widehat C_{\mu,n}=\{x\in\mathbb R^d:\widehat f_{n,\sigma_n}(x)\ge\mu/(2\lambda)\}.
$$

For a measurable region $C$ put $H_P(C)=P(C)-\mu\operatorname{Leb}(C)$,
where $\operatorname{Leb}$ is Lebesgue measure on $\mathbb R^d$.
Vert and Vert's Theorem 9 asserts that

$$
H_P(C_\mu)-H_P(\widehat C_{\mu,n})\longrightarrow 0
\quad\text{in probability as }n\to\infty.
$$

## Expansion

- Justify the passage from $L^2$ convergence to excess-mass convergence on all of $\mathbb R^d$, accounting for the part of $\widehat C_{\mu,n}$ outside the support of $P$ in the comparison of §8.2.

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

- [Convergence of the one-class SVM score in $L^2$](one-class-svm-score-consistency.md)

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–821 (standing assumptions and Theorem 3), Theorems 8 and 9, pp. 823–824, and §8.2, pp. 849–852 (equations (68)–(70), Lemma 32 and Theorem 33).
