# Fourier formula for weak derivatives in $H^s(\mathbb R^n)$

Suppose $s\ge 0$ and $u\in H^s(\mathbb R^n)$. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers with $|\alpha|=\sum_j\alpha_j\le s$, the weak derivative $\partial^\alpha u$ is the $L^2$ inverse Fourier transform

$$
\partial^\alpha u=\mathcal F^{-1}\!\left[\left(\prod_{j=1}^n(i\xi_j)^{\alpha_j}\right)\widehat u(\xi)\right].
$$

The frequency variable is normalized so that the forward kernel is $(2\pi)^{-n/2}e^{-ix\cdot\xi}$. Here the weak derivative is characterized by

$$
\int_{\mathbb R^n}\varphi\,\partial^\alpha u\,dx=(-1)^{|\alpha|}\int_{\mathbb R^n}(\partial^\alpha\varphi)u\,dx
$$

for every smooth compactly supported test function $\varphi$.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](weighted-fourier-realization.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier transform of mixed partial derivatives of a Schwartz function](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md): the unitary angular-frequency convention used here

## Expansion

Attach the differentiation identity on Schwartz test functions used in (7.22) and the uniqueness of a locally integrable weak derivative (Teschl, Lemmas 7.1, pp. 187–188, and 0.41, p. 36).

- Prove that for every $f$ in the Schwartz space $\mathcal S(\mathbb R^n)$ and every multi-index $\alpha$, $(\partial_\alpha f)^\wedge(p) = (ip)^\alpha \hat f(p)$ and $(x^\alpha f(x))^\wedge(p) = i^{|\alpha|}\partial_\alpha \hat f(p)$, and that the Fourier transform maps $\mathcal S(\mathbb R^n)$ into itself (Teschl, 2014, §7.1, Lemma 7.1, equation (7.4), pp. 187–188).
- A locally integrable $f$ on $\mathbb R^n$ satisfies $\int \varphi f\,dx=0$ for every $\varphi\in C_c^\infty(\mathbb R^n)$ if and only if $f=0$ almost everywhere (statement of Teschl, 2014, §0.6, Lemma 0.41, (0.78), pp. 36–37). For the forward direction restrict to real-valued test functions and apply Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` to $f$, viewing complex values as a real vector space. For the converse each product vanishes almost everywhere, so its integral equals the integral of zero. Applying this equivalence to the difference of two candidate derivatives gives uniqueness.
## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, (7.21)–(7.23), p. 195; §7.1, Lemma 7.1, (7.4), pp. 187–188.

## Related topics

- [Weak derivative](../sobolev-embedding-theorem/is-weak-deriv.md) (real-valued formulation)
