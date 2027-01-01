# Poisson integral identity for the damped Fourier series

**Lemma (Lebl, §4.10.2, p. 266, and §4.10.3, pp. 269–270).** Let $g$ be a real, continuous, $2\pi$-periodic function. For integers $n\ge 0$ define $a_n=\frac{1}{\pi}\int_{-\pi}^{\pi}g(\alpha)\cos(n\alpha)\,d\alpha$, and for integers $n\ge 1$ define $b_n=\frac{1}{\pi}\int_{-\pi}^{\pi}g(\alpha)\sin(n\alpha)\,d\alpha$. For every $0\le r<1$ and every real angle $\theta$,

$$\frac{a_0}{2}+\sum_{n=1}^{\infty}r^n\bigl(a_n\cos(n\theta)+b_n\sin(n\theta)\bigr)=\frac{1}{2\pi}\int_{-\pi}^{\pi}\frac{1-r^2}{1-2r\cos(\theta-\alpha)+r^2}\,g(\alpha)\,d\alpha.$$

Substituting the coefficient integrals combines each sine–cosine pair into $\cos(n(\theta-\alpha))$. For fixed $r<1$, the resulting kernel series $1+2\sum_{n\ge1}r^n\cos(n(\theta-\alpha))$ is bounded term by term by a convergent geometric series, uniformly in $\alpha$, so it can be integrated term by term against the bounded function $g$. Summing the two geometric series with ratios $re^{i(\theta-\alpha)}$ and $re^{-i(\theta-\alpha)}$ gives the kernel on the right.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §4.10.2, p. 266 (series and coefficients immediately before Example 4.10.1), and §4.10.3, pp. 269–270 (coefficient substitution and geometric summation of the Poisson kernel).
