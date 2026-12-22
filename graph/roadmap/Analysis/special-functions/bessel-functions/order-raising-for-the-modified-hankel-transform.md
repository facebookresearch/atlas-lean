# Raising the order of a radial Hankel transform by differentiation

For $r>0$ and $\nu\ge-1/2$, use the radial kernel normalization

$$T_\nu f(r)=(2\pi)^{-(\nu+1)}\int_0^\infty f(s)(s/r)^\nu J_\nu(rs)\,s\,ds.$$

A sufficient hypothesis for the following classical integrals and differentiation is that $f$ is integrable and supported on a compact subinterval of $(0,\infty)$. The first half-integer order is a cosine integral, and increasing the order by one is a radial derivative:

$$T_{-1/2} f(r)=\frac1\pi\int_0^\infty f(s)\cos(rs)\,ds,\qquad T_{\nu+1}f(r)=-\frac1{2\pi r}\frac{d}{dr}T_\nu f(r).$$

In dimension $n=2(\nu+1)$ the order shift corresponds to increasing dimension by two without changing the radial input profile.

## Depends on

- [Bessel function of the first kind](bessel-j.md): use the first-kind Bessel function at positive argument; no value of $J_{-1/2}$ at zero is used.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integral uses Lebesgue measure in $s$ with the displayed factor $s$, not unweighted one-dimensional Hankel measure.

## Proof depends on

- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): at order $-1/2$, insert $J_{-1/2}(rs)=\sqrt{2/(\pi rs)}\cos(rs)$. The powers of $r$ and $s$ cancel, and the remaining numerical coefficient is $1/\pi$. The even extension to the real line combines the positive and negative angular-frequency exponentials into twice this cosine integral before the normalization factors are applied.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): from the defining Bessel series, $z^{-\nu}J_\nu(z)$ is a power series in $z^2$ on the positive axis. Its consecutive term ratios in absolute value are $z^2/[4(j+1)(j+\nu+1)]$, giving locally uniform convergence also for the differentiated series. Differentiate the term of degree $2j$ and reindex $j\mapsto j+1$ to obtain $(z^{-\nu}J_\nu(z))^\prime=-z^{-\nu}J_{\nu+1}(z)$. Consequently $\partial_r[(s/r)^\nu J_\nu(rs)]=-r(s/r)^{\nu+1}J_{\nu+1}(rs)$. On a compact neighborhood of each $r>0$ and the compact support in $s$, this derivative including the weight $s$ is bounded; multiplying by $|f(s)|$ gives an integrable majorant. Integrate the derivative and divide by $-2\pi r$; the extra $1/(2\pi)$ changes the prefactor to $(2\pi)^{-(\nu+2)}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=217), AMS Graduate Studies in Mathematics 157 (2014), §7.5. The cosine base case and order recurrence are posed as an exercise in Problem 7.14, printed p. 205. The normalization used here is Theorem 7.22, (7.61)–(7.62), p. 203, with the order equal to half the dimension minus one; the Bessel series is in Problem 7.13, p. 204.
