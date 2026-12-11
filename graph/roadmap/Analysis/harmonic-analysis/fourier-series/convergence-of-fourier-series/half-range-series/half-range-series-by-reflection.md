# Half-range Fourier series by odd and even reflection

Let $L>0$, let $f:[0,L]\to\mathbb R$ be piecewise smooth, and put $q_n=n\pi/L$. Reflect $f$ onto $(-L,0)$ using $f(-t)$ for the even reflection or $-f(-t)$ for the odd reflection, retain $f$ on $[0,L]$, and repeat with period $2L$. In the odd case assume $f(0)=f(L)=0$ so that the periodic function is odd at the endpoints as well.

**Even reflection.** All sine coefficients vanish. The Fourier series of the reflected function is

$$\frac{a_0}{2}+\sum_{n=1}^\infty a_n\cos(q_nt),\qquad a_n=\frac{2}{L}\int_0^L f(s)\cos(q_ns)\,ds\quad(n\ge0).$$

**Odd reflection.** All cosine coefficients, including $a_0$, vanish. Its Fourier series is

$$\sum_{n=1}^\infty b_n\sin(q_nt),\qquad b_n=\frac{2}{L}\int_0^L f(s)\sin(q_ns)\,ds\quad(n\ge1).$$

For either reflection $F$, these partial sums converge to $F(t)$ at a continuity point. At any discontinuity their limit is $\bigl(F(t^-)+F(t^+)\bigr)/2$, using the one-sided limits of the periodic reflection rather than the assigned point value.

## Depends on

- [Piecewise smooth real data on a finite interval](piecewise-smooth-interval-data.md)
- [Real Fourier coefficients on a symmetric period](real-coefficients-on-a-symmetric-period.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Integral of an odd function over a symmetric interval](../../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/odd-integral-eq-zero.md): the unwanted coefficients integrate an odd product.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): reflection carries the negative half of the integral to the positive half with absolute Jacobian one; for an even product the contributions add.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): its midpoint rule applies to the reflected data after rescaling the period to $2\pi$ and verifying bounded variation.

## Expansion

Connect the piecewise smooth hypothesis in Lebl’s Theorems 4.3.1 and 4.4.1 (pp. 211 and 220) to bounded variation of the rescaled reflections, so the available Dirichlet–Jordan theorem can supply the midpoint limit.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.4.1, p. 218, reflection and endpoint convention; §4.4.2, pp. 219–220, parity of the coefficient integrands and Theorem 4.4.1; §4.3.2, Theorem 4.3.1 and the paragraph on values at discontinuities, p. 211.
