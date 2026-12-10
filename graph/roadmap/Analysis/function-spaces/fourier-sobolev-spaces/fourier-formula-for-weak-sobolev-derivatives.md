# Fourier formula for weak derivatives in $H^s(\mathbb R^n)$

Suppose $s\ge 0$ and $u\in H^s(\mathbb R^n)$. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers with $|\alpha|=\sum_j\alpha_j\le s$, the weak derivative $\partial^\alpha u$ is the $L^2$ inverse Fourier transform

$$
\partial^\alpha u=\mathcal F^{-1}\!\left[\left(\prod_{j=1}^n(i\xi_j)^{\alpha_j}\right)\widehat u(\xi)\right].
$$

The frequency variable is normalized so that the forward kernel is $(2\pi)^{-n/2}e^{-ix\cdot\xi}$.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](weighted-fourier-realization.md)
- [Weak derivative](../sobolev-embedding-theorem/is-weak-deriv.md)
- [Mixed partial derivative](../sobolev-embedding-theorem/mixed-deriv.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Expansion

Attach the differentiation identity on Schwartz test functions used in (7.22) and the uniqueness of a locally integrable weak derivative (Teschl, Lemmas 7.1, pp. 187–188, and 0.41, p. 36).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, (7.21)–(7.23), p. 195; §7.1, Lemma 7.1, (7.4), pp. 187–188.
