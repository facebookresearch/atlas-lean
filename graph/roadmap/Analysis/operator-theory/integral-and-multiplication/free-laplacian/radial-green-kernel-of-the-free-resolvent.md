# Radial Green kernel of the free resolvent

For the negative Laplacian $H_0$ with domain $H^2(\mathbb R^n)$, $n\ge1$, put $R_0(z)=(H_0-zI)^{-1}$. For every $z\in\mathbb C\setminus[0,\infty)$ and $u\in L^2(\mathbb R^n)$ the resolvent is given, almost everywhere, by

$$
(R_0(z)u)(x)=\int_{\mathbb R^n}G_n(z,|x-y|)\,u(y)\,dy.
$$

For $r>0$ and $\operatorname{Re}z<0$ the kernel is

$$
G_n(z,r)=\int_0^\infty (4\pi t)^{-n/2}\exp\!\left(tz-\frac{r^2}{4t}\right)dt.
$$

For every $z\in\mathbb C\setminus[0,\infty)$, write $a=\sqrt{-z}$ with $\operatorname{Re}a>0$, and $\nu=n/2-1$. Then

$$
G_n(z,r)=\frac{1}{2\pi}\left(\frac{a}{2\pi r}\right)^\nu K_\nu(ar),
\qquad K_\nu(w)=\int_0^\infty e^{-w\cosh s}\cosh(\nu s)\,ds\quad(w>0).
$$

Here $K_\nu$ is the modified Bessel function of the second kind; the power uses the principal branch. In dimensions one and three the respective kernels are

$$
G_1(z,r)=\frac{e^{-ar}}{2a},\qquad G_3(z,r)=\frac{e^{-ar}}{4\pi r}.
$$

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The free resolvent as a Laplace transform](laplace-transform-formula-for-the-free-resolvent.md)
- [Fundamental solution of the heat equation](../../../partial-differential-equations/heat-equation/heat-kernel.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [The free resolvent as a Laplace transform](laplace-transform-formula-for-the-free-resolvent.md)
- [Fundamental solution of the heat equation](../../../partial-differential-equations/heat-equation/heat-kernel.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Expansion

Attach the bounded invertibility of $H_0-z$ for every $z\notin[0,\infty)$, obtained from multiplication by $|\xi|^2-z$ under the Fourier realization (Teschl, §7.3, Theorem 7.17 and (7.32), p. 198), and the Bessel evaluations and estimates and the analytic continuation of the integrated kernel used in §7.5, (7.52)–(7.59), pp. 202–203.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.5, (7.49)–(7.53), p. 202, and (7.56)–(7.59) with the continuation argument, pp. 202–203.

## Related topics

- [Meromorphic continuation of the cutoff resolvent](../../semiclassical-analysis/meromorphic-continuation-of-cutoff-resolvent.md)
- [Derivatives of the Bessel kernel](../../../special-functions/bessel-kernel/has-deriv-at-bessel-kernel-and-has-deriv.md)
