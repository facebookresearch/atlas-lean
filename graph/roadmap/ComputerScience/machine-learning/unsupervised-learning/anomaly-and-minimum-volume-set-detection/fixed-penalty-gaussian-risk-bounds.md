# Risk bounds and classification with a fixed Gaussian kernel penalty

Let $(X_i,Y_i)_{i=1}^n$, $n\ge1$, be independent copies of $(X,Y)$ with
law $P$ on $\mathbb R^d\times\{-1,1\}$, $d\ge1$. The law of $X$ has compact
support and bounded Lebesgue density $\rho$. Write $\eta(x)=P(Y=1\mid X=x)$
for a measurable conditional probability. For bandwidth $\sigma>0$, take
the normalized Gaussian kernel and its space $\mathcal H_\sigma$ as in the
one-class score. With $\lambda>0$ fixed and a convex loss
$\phi:\mathbb R\to[0,\infty)$, the problem is to compare the minimizer over
$\mathcal H_\sigma$ of

$$
\frac1n\sum_{i=1}^n\phi(Y_i f(X_i))+\lambda\|f\|_{\mathcal H_\sigma}^2
$$

with the minimizer over measurable $f:\mathbb R^d\to\mathbb R$ of

$$
R_{\phi,0}(f)=\mathbb E[\phi(Yf(X))]+\lambda\int_{\mathbb R^d}f(x)^2\,dx.
$$

## Expansion

- Identify the minimizer of $R_{\phi,0}$ by minimizing $\rho(x)[\eta(x)\phi(a)+(1-\eta(x))\phi(-a)]+\lambda a^2$ over $a\in\mathbb R$ and specialize it to hinge loss (Lemma 1 and equation (64)).
- Bound squared $L^2$ distance to the minimizer by excess risk divided by $\lambda$ (Lemma 7 and Theorem 26).
- Establish the limit of the Gaussian norms for functions in a fixed $\mathcal H_\tau$, $\tau>0$, and the convolution estimates using the translation modulus (Lemmas 11–13).
- Separate the approximation and sample errors in Theorem 3, equation (5), using the decomposition in Lemma 14, the sample bound in Lemma 15 and the covering numbers in Lemma 20.
- For Lipschitz loss and an integrable minimizer, check the bandwidth condition $\sigma_n\to0$ and $n\sigma_n^{d+\epsilon}\to\infty$ for some $\epsilon>0$ against both sample terms in (5), with auxiliary widths $s_n\to0$ and $\sigma_n/s_n\to0$.
- Determine separately whether exponentially shrinking bandwidths can defeat consistency.
- Relate convergence in regularized risk to convergence of the classification error to its infimum for hinge loss and isolate the low-density hypothesis for the quantitative comparison (Theorems 4 and 6).

## Depends on

- [Gaussian one-class SVM score](gaussian-one-class-svm-score.md)
- [Translation modulus in $L^1$](l1-translation-modulus.md)
- [Scalar kernel of a real reproducing kernel Hilbert space](../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/kernel-value.md)
- [Regularized risk in a reproducing kernel Hilbert space](../../../../Analysis/hilbert-spaces/representer-theorem/regularized-risk.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–823 (Lemma 1, Definition 2, Theorems 3, 4 and 6, Lemma 7), §§3–5, pp. 825–837 (Lemmas 11–15 and 20), Theorem 26, pp. 841–842, §6.5, p. 845, and §7, pp. 846–848 (equation (64) and proof of Theorem 6).
