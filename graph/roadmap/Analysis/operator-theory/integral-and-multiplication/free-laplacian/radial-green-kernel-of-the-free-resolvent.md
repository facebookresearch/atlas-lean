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
- [Fundamental solution of the heat equation](../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

- [The free resolvent as a Laplace transform](laplace-transform-formula-for-the-free-resolvent.md)
- [Fundamental solution of the heat equation](../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Asymptotics of the modified Bessel kernel](modified-bessel-k-asymptotics-and-continuation.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex hyperbolic cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)

## Expansion

- Prove that for every $z \in \mathbb C \setminus [0, \infty)$, $H_0 - zI$ is boundedly invertible on $L^2(\mathbb R^n)$ with $\widehat{R_0(z)u}(\xi) = (|\xi|^2 - z)^{-1} \widehat u(\xi)$ (Teschl, 2014, Section 7.3, Equation (7.32) and Theorem 7.17, p. 198).
- Prove that for every $t > 0$ and $u \in L^2(\mathbb R^n)$, $(e^{-tH_0}u)(x) = (4\pi t)^{-n/2} \int_{\mathbb R^n} \exp(-|x - y|^2 / (4t)) u(y)\, dy$ (stated without proof in Teschl, 2014, Section 7.5, Equation (7.49), p. 202).
- Prove that, with the [hyperbolic cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md) $\cosh$, for real $z < 0$ and $r > 0$, $\int_0^\infty (4\pi t)^{-n/2} \exp(tz - r^2 / (4t))\, dt = \frac{1}{2\pi} (\sqrt{-z} / (2\pi r))^{n/2 - 1} \int_0^\infty \cosh((n/2 - 1) s) \exp(-\sqrt{-z}\, r \cosh s)\, ds$ (Teschl, 2014, Section 7.5, Equation (7.52), p. 202).
- Prove that for all [Schwartz functions](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md) $\phi, \psi \in \mathcal S(\mathbb R^n)$, the double integral $\int_{\mathbb R^n} \int_{\mathbb R^n} \phi(x) G_n(z, |x - y|) \psi(y)\, dy\, dx$ is [holomorphic](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on $\mathbb C \setminus [0, \infty)$ (stated without proof in Teschl, 2014, Section 7.5, Equation (7.57), p. 203).
- Prove that for every $z \in \mathbb C \setminus [0, \infty)$ and $\phi, \psi \in \mathcal S(\mathbb R^n)$, $\langle \bar\phi, R_0(z)\psi \rangle = \int_{\mathbb R^n} \int_{\mathbb R^n} \phi(x) G_n(z, |x - y|) \psi(y)\, dy\, dx$ (Teschl, 2014, Section 7.5, Equation (7.57), p. 203).
- Prove that convolution on $\mathbb R^n$ by an $L^1(\mathbb R^n)$ kernel defines a [bounded operator](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $L^2(\mathbb R^n)$ (stated without proof in Dyatlov, 2026, Section 12.1.4, Remark 12.11).
- Prove that for $n = 1$ with $a = \sqrt{-z}$ ($\operatorname{Re} a > 0$) and $r > 0$, $\frac{1}{2\pi}(a/(2\pi r))^{-1/2} K_{-1/2}(ar) = e^{-ar}/(2a)$ (stated without proof in Teschl, 2014, Section 7.5, Equation (7.58), p. 203).
- Prove that for $n = 3$ with $a = \sqrt{-z}$ ($\operatorname{Re} a > 0$) and $r > 0$, $\frac{1}{2\pi}(a/(2\pi r))^{1/2} K_{1/2}(ar) = e^{-ar}/(4\pi r)$ (stated without proof in Teschl, 2014, Section 7.5, Equation (7.59), p. 203).

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, 2014, §7.5, (7.49)–(7.53), p. 202 (heat kernel for positive time, resolvent integral for $\operatorname{Re}z<0$, and modified Bessel kernel); (7.55)–(7.59), pp. 202–203 (kernel asymptotics, continuation of the Schwartz pairings in (7.57), the resulting operator formula (7.50) for all $z\notin[0,\infty)$, and the one- and three-dimensional constants). For the $L^1$-kernel convolution bound on $L^2$, see S. Dyatlov, [*Lecture notes for 18.155*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=144), 1 December 2026, §12.1.4, Lemma 12.10 and Remark 12.11; the extra $L^2$ assumption on the kernel in the lemma is for convergence at every point, not for the almost-everywhere formulation.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), read (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917).

## Related topics

- [Meromorphic continuation of the cutoff resolvent](../../semiclassical-analysis/meromorphic-continuation-of-cutoff-resolvent.md)
- [Derivatives of the Bessel kernel](../../../special-functions/bessel-kernel/has-deriv-at-bessel-kernel-and-has-deriv.md)
