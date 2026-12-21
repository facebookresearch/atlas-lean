# Calibrated bandwidth for a one-class SVM

Let $X_1,X_2,\ldots$ be independent observations with common law $P$ on
$\mathbb R^d$, $d\ge 1$, and fix $\lambda>0$. For a measurable function
$f:\mathbb R^d\to\mathbb R$ put

$$
R_0(f)=\int_{\mathbb R^d}\max\{0,1-f(x)\}\,dP(x)
+\lambda\int_{\mathbb R^d} f(x)^2\,dx,
\qquad R_0^*=\inf_f R_0(f).
$$

The second integral uses Lebesgue measure. The infimum ranges over all such
measurable functions, allowing infinite risk. A sequence of positive
bandwidths $(\sigma_n)_{n\ge1}$ is **well calibrated** for this law and
penalty if the Gaussian one-class SVM scores fitted to the first $n$
observations satisfy

$$
R_0(\widehat f_{n,\sigma_n})\longrightarrow R_0^*
\quad\text{in probability as } n\to\infty.
$$

## Depends on

- [Gaussian one-class SVM score](gaussian-one-class-svm-score.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

None.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), §2, pp. 819–820 (risks and sampling), p. 824 immediately before Theorem 9 (bandwidth criterion), and §8, p. 849 (one class).
