# Vanishing cell mass as a perturbation of a background potential

Let $q_1,q_2$ be real potentials on the line. For $q_1$ assume either $q_1\in L^2_{\rm loc}$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q_1|^2<\infty$, or $q_1\in L^1_{\rm loc}$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q_1|<\infty$. Suppose $q_2\in L^1_{\rm loc}$ and $\int_j^{j+1}|q_2|\to0$ as $|j|\to\infty$. Then $H_{q_1+q_2}$ is self-adjoint and

$$\sigma_{\rm ess}(H_{q_1+q_2})=\sigma_{\rm ess}(H_{q_1}).$$

The comparison is with the background operator $H_{q_1}$, not necessarily with the free one.

Here the essential spectrum omits isolated eigenvalues of finite multiplicity.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md): specifies the form realization.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on


- [Vanishing cell masses preserve the free essential spectrum](vanishing-cell-masses-preserve-the-free-essential-spectrum.md): the truncation argument controls the form operator of a distant tail in norm; equality of essential spectra alone does not imply relative form compactness.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): on a unit-length cell the squared-mass bound implies the absolute-mass bound by (9.122).
- [Relative form compactness at a real shift](relative-form-compactness.md)
- [Absolute cell masses bound the tail form operator](line-potential-tail-form-bound.md)
- [A relatively form-compact perturbation has form bound zero](form-compactness-gives-zero-form-bound.md)
- [Compact inverse difference for form representatives](compact-form-perturbation-of-form-sum.md)

## Expansion

For each positive integer $N$, establish compactness of the free form operator at a fixed real shift $\lambda>2$ for the interior potential equal to $q_2$ on $[-N,N]$ and zero outside. Use the tail bound to show that these compact operators converge in operator norm to the free form operator of $q_2$, giving relative form compactness in the sense of (6.45). The compact resolvent comparison for the interior in Lemma 9.35 does not establish compactness of its form operator. To complete the application of Corollary 6.27 to Corollary 9.36, supply the representation theorem for closed semibounded forms (Theorem 2.14) and KLMN (Theorem 6.24) for the two form sums. Then supply the form-sum resolvent formula (Theorem 6.25) to identify the compact difference of sandwiched inverses with the resolvent difference at a common shift, and Weyl’s theorem for compact resolvent differences (Theorem 6.19) to deduce equality of the essential spectra.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Corollary 9.36 and the paragraph following it, p. 252, with (9.120)–(9.123), pp. 250–251; §6.4, Lemma 6.23, p. 173, and §6.5, Corollary 6.27, p. 177. The text invokes the operator or form change-of-background result; for an absolute-mass perturbation the relevant hypothesis in Corollary 6.27 is relative form compactness.
