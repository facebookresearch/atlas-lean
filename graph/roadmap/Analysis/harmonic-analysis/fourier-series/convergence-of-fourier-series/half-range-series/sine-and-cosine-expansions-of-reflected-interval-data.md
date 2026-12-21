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
- [Midpoint convergence on a full period for piecewise smooth data](midpoint-convergence-on-a-full-period-for-piecewise-smooth-data.md): apply to each periodic reflection, including at the joins.

## Proof depends on

- [Integral of an odd function over a symmetric interval](../../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/odd-integral-eq-zero.md): the unwanted coefficients integrate an odd product.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): reflection carries the negative half of the integral to the positive half with absolute Jacobian one; for an even product the contributions add.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12 (11 December 2026), §4.4.1, p. 218 (reflections; Exercise 4.4.2 asks about parity with zero odd endpoint data); §4.4.2, pp. 219 to 220 (parity calculations and Theorem 4.4.1, including the constant term); §4.3.2, p. 211 (Theorem 4.3.1 and the discussion of changing point values). The pointwise odd convention here uses zero for both endpoint values before reflection.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`intervalIntegral.integral_congr_Ioo_of_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1256) (the integral on the half interval is unaffected by changing only endpoint values).
