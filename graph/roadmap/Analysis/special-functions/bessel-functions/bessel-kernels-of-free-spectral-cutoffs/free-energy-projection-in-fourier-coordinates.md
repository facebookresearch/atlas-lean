# Fourier representation of the free energy projection on the line

Let $H_0=-d^2/dx^2$ on complex $L^2(\mathbb R,dx)$ with domain $H^2(\mathbb R)$, using weak derivatives. Write $P_E=\mathbf 1_{[0,E)}(H_0)$ for its spectral projection at real cutoff $E$. Use the unitary Fourier transform whose convention on Schwartz functions is

$$
\widehat f(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-ix\xi}f(x)\,dx.
$$

For $E>0$ put $k=\sqrt E$. For every $f\in L^2(\mathbb R,dx)$,

$$
\widehat{P_E f}(\xi)=\mathbf 1_{(-k,k)}(\xi)\widehat f(\xi)
\quad\text{for almost every }\xi\in\mathbb R.
$$

For $E\le 0$, $P_E=0$. For every real $E$ the projection $\mathbf 1_{(-\infty,E]}(H_0)$ also equals $P_E$.

## Depends on

- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^2=W^{2,2}$ componentwise in dimension one.
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Fourier multiplier on its maximal $L^2$ domain](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md)
- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Real square root](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Plancherel inner-product identity](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the frequency $w$ there corresponds to $\xi=2\pi w$ here.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Uniqueness of the spectral resolution of a self-adjoint operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Expansion

Identify the spectral measure of multiplication by $\xi^2$ on its maximal Lebesgue $L^2$ domain. Account for the endpoint level sets, including the level $E=0$.

## Sources

The multiplier formula and the comparison of endpoints are derived here. For the operator and cutoff conventions:

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.3, (7.31)–(7.32), p. 198; §7.5, (7.63), p. 204)][teschl2014mathematical] (not read; unverified).

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216
