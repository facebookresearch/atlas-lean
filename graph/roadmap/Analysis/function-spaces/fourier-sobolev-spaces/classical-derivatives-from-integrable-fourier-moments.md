# Classical derivatives from integrable Fourier moments

Let $k$ be a nonnegative integer and let $u$ belong to $L^1(\mathbb R^n)$ or to $L^2(\mathbb R^n)$, with complex values. In either case suppose

$$
\int_{\mathbb R^n}(1+|\xi|^k)|\widehat u(\xi)|\,d\xi<\infty.
$$

Then $u$ has a representative $v\in C_0^k(\mathbb R^n)$. With the forward kernel $(2\pi)^{-n/2}e^{-ix\cdot\xi}$, its classical derivatives are given, for $|\alpha|\le k$, by

$$
\partial^\alpha v(x)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi}(i\xi)^\alpha\widehat u(\xi)\,d\xi,
\qquad (i\xi)^\alpha=\prod_{j=1}^n(i\xi_j)^{\alpha_j}.
$$

## Depends on

- [The spaces $C_0^k(\mathbb R^n)$](derivatives-vanishing-at-infinity.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Mixed partial derivative](../sobolev-embedding-theorem/mixed-deriv.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Riemann–Lebesgue lemma on $\mathbb R^n$](riemann-lebesgue-on-euclidean-space.md)

## Proof depends on

- [Fourier integral for $L^1\cap L^2$ data on $\mathbb R^n$](integral-formula-on-l1-intersect-l2.md)
- [Riemann–Lebesgue lemma on $\mathbb R^n$](riemann-lebesgue-on-euclidean-space.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach the almost-everywhere Fourier inversion statement for $u,\widehat u\in L^1$ without assuming $u$ continuous (Teschl, §7.1, paragraph after Lemma 7.7, p. 191).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, Lemma 7.13, (7.25) and its proof, p. 196; §7.1, Lemma 7.6, p. 190 and inversion after Lemma 7.7, p. 191.
