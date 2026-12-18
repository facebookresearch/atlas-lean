# An integrable exponential weight gives a holomorphic Fourier strip

Let $a>0$ and let $f:\mathbb R\to\mathbb C$ be Lebesgue measurable with

$$\int_{\mathbb R}|f(x)|e^{a|x|}\,dx<\infty.$$

In angular frequency, the Fourier transform of $f$ extends holomorphically from $\mathbb R$ to $|\operatorname{Im}z|<a$. The extension in the symmetric Fourier normalization is

$$F(z)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}f(x)e^{-izx}\,dx.$$

This hypothesis concerns the weighted integral, not a pointwise exponential bound on $f$.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md): the linked transform uses $e^{-2\pi ixw}$; here its argument is $w=z/(2\pi)$ and its value is multiplied by $(2\pi)^{-1/2}$.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy here is complex differentiability at every point of the open strip.

## Proof depends on

- [Fourier–Laplace transform on the real axis](fourier-laplace-of-real.md): on the real axis the complex-frequency integral agrees with the real-frequency transform after the stated scaling. Since $e^{a|x|}\ge1$, the ordinary Fourier integral exists absolutely.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): fix an interior $z_0$ and choose $c$ with $|\operatorname{Im}z_0|<c<a$. On a neighborhood where $|\operatorname{Im}z|\le c$, the integrand without its constant factor has modulus at most $|f(x)|e^{c|x|}$. Its complex derivative is $-ix f(x)e^{-izx}$ and has modulus at most $|f(x)|e^{a|x|}/(e(a-c))$, since $r e^{-(a-c)r}\le1/(e(a-c))$ for $r\ge0$. The integrand and derivative slices are measurable and both bounds are integrable. Differentiation under the integral therefore gives a complex derivative at $z_0$, without requiring the weighted first moment at exponent $a$.

## Related topics

- [The Fourier–Laplace transform of an integrable compactly supported function is entire](differentiable-fourier-laplace.md): a compactly supported integrable input satisfies the weighted hypothesis for every $a>0$, so the strips cover the plane and the same integral is entire.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=206), AMS Graduate Studies in Mathematics 157 (2014), §7.1. Analytic continuation to the strip is posed as an exercise in Problem 7.8, printed p. 194. The normalization is (7.3), p. 187; Lemma 7.7, p. 191, uses this integral for $L^1$ data.
