# Hankel kernel for functions of the free Laplacian

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)$, $n\ge1$, and write $\nu=n/2-1$. Suppose the measurable spectral function $f$ satisfies

$$
\int_0^\infty |f(s^2)|^2s^{n-1}\,ds<\infty.
$$

On its $L^2$ domain, $f(H_0)$ has the radial convolution kernel $F$:

$$
(f(H_0)u)(x)=\int_{\mathbb R^n}F(|x-y|)u(y)\,dy,
\qquad \int_0^\infty |F(r)|^2r^{n-1}\,dr<\infty.
$$

In terms of the Bessel function $J_\nu$ of the first kind, the order-$\nu$ Hankel transform gives

$$
F(r)=(2\pi)^{-n/2}\int_0^\infty f(s^2)(s/r)^\nu J_\nu(sr)\,s\,ds\qquad(r>0).
$$

The transform is understood by truncating the $s$-integral and taking its limit in the radial $L^2$ norm, not by assuming absolute convergence.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Fourier multiplier on its maximal $L^2$ domain](fourier-multiplier-on-its-maximal-domain.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Convolution kernel of a square-integrable Fourier symbol](kernel-of-a-square-integrable-fourier-multiplier.md)
- [Radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Boundary-value limit of the radial free Green kernel](bessel-green-kernel-boundary-limit.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Expansion

Attach the weighted version of Stone’s formula (§4.1, Problem 4.3, p. 135) and the boundary-value identity for the Bessel kernel used in the proof of Theorem 7.22 (p. 204).

- Prove that for $g(\xi) = f(|\xi|^2) \in L^2(\mathbb R^n)$, its inverse Fourier transform $\check g$ depends only on $|x|$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 203).
- Prove that $G_n(\lambda - i\varepsilon, r) = \overline{G_n(\lambda + i\varepsilon, r)}$ for every $\lambda \in \mathbb R$, $\varepsilon > 0$, and $r > 0$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 203).
- Prove that for $f \in C_c(0, \infty)$ and $u \in C_c(\mathbb R^n)$, $(f(H_0)u)(x) = \lim_{\varepsilon \downarrow 0} \frac{1}{\pi} \int_0^\infty f(\lambda) \int_{\mathbb R^n} \operatorname{Im} G_n(\lambda + i\varepsilon, |x - y|) u(y)\, dy\, d\lambda$ in $L^2(\mathbb R^n)$ (stated without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 203).
- Prove that for $f \in C_c(0, \infty)$ and $r > 0$, $\frac{1}{4\pi} \int_0^\infty f(\lambda) (\sqrt{\lambda} / (2\pi r))^\nu J_\nu(r\sqrt{\lambda})\, d\lambda = (2\pi)^{-n/2} \int_0^\infty f(s^2) (s / r)^\nu J_\nu(sr)\, s\, ds$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 204).
- Prove that $C_c(0, \infty)$ is dense in the weighted $L^2$ space of [measurable functions](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f$ satisfying $\int_0^\infty |f(s^2)|^2 s^{n-1}\, ds < \infty$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 203).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.5, Theorem 7.22, (7.60)–(7.62), p. 203, and the end of its proof and the Hankel-transform convention, p. 204.
- Copy read: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, author's online edition <https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf> (PDF of 13 March 2018, SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917): §7.5, Theorem 7.22 and its proof, pp. 203–204.
