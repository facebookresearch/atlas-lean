# Height factors for bounded separated half-strip modes

Consider $0<x<L$, $y>0$, with $L>0$, and the homogeneous side conditions $(\alpha_0 u_x-\alpha u)(0,y)=0$ and $(\beta_0u_x+\beta u)(L,y)=0$. The two coefficient pairs are real and neither pair is zero. Let $X$ be a nonzero real transverse eigenfunction: $-X''=\lambda X$ on $(0,L)$ with these same endpoint conditions on $X,X'$. Assume $\lambda\ge0$. For a separated harmonic mode $u(x,y)=X(x)Y(y)$ that stays bounded on the half-strip, the height factor is

$$Y(y)=A e^{-\sqrt{\lambda}\,y}\quad(\lambda>0),\qquad Y(y)=A\quad(\lambda=0).$$

At a zero eigenvalue the surviving factor is constant **in height**; this does not require the transverse eigenfunction to be constant.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): substitution gives $Y''=\lambda Y$. For positive $\lambda$ the two opposite exponentials span by initial-value uniqueness on each finite height interval; at zero the solutions are affine. At any fixed $x$ with $X(x)\ne0$, boundedness excludes the growing exponential or nonzero affine slope.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=225), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.3, (6.2.18)–(6.2.23), pp. 215–216, and Remark 6.2.2(a), p. 216; the separated side conditions use the convention of (6.2.2), p. 213.
