# Unitary angular-frequency Fourier transform of a Gaussian with complex coefficient

Let $w\in\mathbb C$ with $\operatorname{Re}w>0$, and let $g_w(x)=e^{-wx^2/2}$ for real $x$. Then $g_w$ is Lebesgue integrable on $\mathbb R$, and for every real $p$

$$\widehat{g_w}(p)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-ipx}e^{-wx^2/2}\,dx=w^{-1/2}\,e^{-p^2/(2w)},$$

where $w^{-1/2}$ is the principal power, the reciprocal of the principal square root of $w$; it has positive real part.

## Depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the complex exponential.
- [A single-valued power for complex arguments](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md): the principal power $w^{-1/2}$.
- [Selecting the half power](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-complex-square-root/selecting-the-half-power.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the factor $\sqrt{2\pi}$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md): with $V=\mathbb R$, $b=w/2$ and frequency $p/(2\pi)$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-wx^2/2}|=e^{-(\operatorname{Re}w)x^2/2}$.
- [Gaussian integral](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrability of $e^{-(\operatorname{Re}w)x^2/2}$.
- For $\operatorname{Re}w>0$ and real $r>0$, the principal powers satisfy $(r/w)^{1/2}=r^{1/2}w^{-1/2}$, and $w^{-1/2}$ has positive real part, since the principal argument of $w$ lies in $(-\pi/2,\pi/2)$ (plain text).

## Expansion

- Check this statement against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.3, (7.8), printed pp. 188–189.

## Sources

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.3, (7.8), printed pp. 188–189, for the Fourier transform of a Gaussian with complex quadratic coefficient of positive real part. The one-dimensional statement above is also derived here from the Fourier transform of a Gaussian on a real inner product space.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
