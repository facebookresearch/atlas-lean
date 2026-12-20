# Half-range Fourier series by odd and even reflection

Let $L>0$, let $f:[0,L]\to\mathbb R$ be piecewise smooth, and put $q_n=n\pi/L$. On $0<t<L$ both reflections agree with $f(t)$; on $-L<t<0$ the even reflection is $f(-t)$ and the odd reflection is $-f(-t)$. Repeat with period $2L$. For the even reflection retain the endpoint values of $f$; for the pointwise odd representative set its values at $0$ and $L$ to zero. This odd representative agrees with the prescribed endpoint values exactly when $f(0)=f(L)=0$; these equalities are not needed for the coefficient formulas.

**Even reflection.** All sine coefficients vanish. The Fourier series of the reflected function is

$$\frac{a_0}{2}+\sum_{n=1}^\infty a_n\cos(q_nt),\qquad a_n=\frac{2}{L}\int_0^L f(s)\cos(q_ns)\,ds\quad(n\ge0).$$

**Odd reflection.** All cosine coefficients, including $a_0$, vanish. Its Fourier series is

$$\sum_{n=1}^\infty b_n\sin(q_nt),\qquad b_n=\frac{2}{L}\int_0^L f(s)\sin(q_ns)\,ds\quad(n\ge1).$$

For either reflection $F$, these partial sums converge to $F(t)$ at a continuity point. At any discontinuity their limit is $\bigl(F(t^-)+F(t^+)\bigr)/2$, using the one-sided limits of the periodic reflection rather than the assigned point value.

## Depends on

- [Piecewise smooth real data on a finite interval](piecewise-smooth-interval-data.md)
- [Real Fourier coefficients on a symmetric period](real-coefficients-on-a-symmetric-period.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Integral of an odd function over a symmetric interval](../../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/odd-integral-eq-zero.md): the unwanted coefficients integrate an odd product.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): reflection carries the negative half of the integral to the positive half with absolute Jacobian one; for an even product the contributions add.

## Expansion

Supply the full-period midpoint convergence result of Lebl’s Theorem 4.3.1 (p. 211) for the piecewise smooth periodic reflections used in Theorem 4.4.1 (p. 220).

## Related topics

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): a bounded-variation result for complex symmetric partial sums, related to Lebl’s piecewise smooth midpoint theorem.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §4.4.1, p. 218, reflects the given values and normally assumes zero odd endpoint data; checking parity under this convention is posed as an exercise in Exercise 4.4.2. Here the odd representative is set to zero at both endpoints, which changes neither coefficient integrals nor one-sided limits. For the half-range coefficients see §§4.4.1–2, pp. 218–220, Theorem 4.4.1; for convergence to the periodic midpoint see §4.3.2, Theorem 4.3.1 and the following paragraph, p. 211.
