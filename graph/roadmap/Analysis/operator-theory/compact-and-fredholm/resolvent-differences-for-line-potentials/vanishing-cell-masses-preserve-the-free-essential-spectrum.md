# Vanishing cell masses preserve the free essential spectrum

Let $q$ be real and locally integrable on $\mathbb R$. Assume its absolute unit-interval masses satisfy

$$\lim_{|j|\to\infty}\int_j^{j+1}|q(x)|\,dx=0,\qquad j\in\mathbb Z.$$

For the corresponding form sum $H_q$ and free operator $H_0=-d^2/dx^2$ on $L^2(\mathbb R)$, the resolvent difference $(H_q-zI)^{-1}-(H_0-zI)^{-1}$ is compact at common resolvent points. In particular $\sigma_{\rm ess}(H_q)=\sigma_{\rm ess}(H_0)=[0,\infty)$. Here the essential spectrum is the spectrum after removing isolated eigenvalues of finite multiplicity.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md): specifies the form realization.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): the limit in operator norm of the compact resolvent differences is compact.
- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-ideal-and-cyclic-trace.md): the compact-interior comparison in Lemma 9.35 yields a trace-class difference; this link gives compactness once trace class is established.
- [Removing the compact interior gives a trace-class resolvent difference](removing-the-compact-interior-gives-a-trace-class-resolvent-difference.md): compares the full potential with its tail at a common point below both spectra.
- [Vanishing cell masses give norm convergence of tail resolvents](vanishing-cell-masses-give-norm-convergence-of-tail-resolvents.md): shows that the tail resolvents converge to the free resolvent at a fixed negative point.

## Expansion


At a sufficiently negative point, the full resolvent minus the tail resolvent is trace class, and the tail resolvents converge in operator norm to the free resolvent. Thus the full-minus-free difference is compact at that point by norm closure of the compact operators. It remains to link the transport identity at other common resolvent points (Teschl, §6.4, Lemma 6.21, p. 172), Weyl’s resolvent criterion (§6.4, Theorem 6.19, (6.35)–(6.36), pp. 171–172), and the free spectrum (§7.3, Theorem 7.17, p. 198).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=263), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Lemma 9.35, (9.123), and its truncation proof, pp. 251–252; §6.4, discrete and essential spectra, p. 170, and Theorem 6.19, (6.35)–(6.36), pp. 171–172; compare the form-resolvent formula (6.44), p. 176. See also §6.4, Lemma 6.21, p. 172.
