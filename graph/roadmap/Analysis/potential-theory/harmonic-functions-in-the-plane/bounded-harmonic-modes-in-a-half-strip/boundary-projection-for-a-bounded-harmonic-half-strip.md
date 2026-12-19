# Boundary projection for a bounded harmonic half-strip

Consider $0<x<L$, $y>0$, with $L>0$, and the homogeneous side conditions $(\alpha_0 u_x-\alpha u)(0,y)=0$ and $(\beta_0u_x+\beta u)(L,y)=0$. The two coefficient pairs are real and neither pair is zero. Suppose that $-X''=\lambda X$ on $(0,L)$, with $(\alpha_0 X'-\alpha X)(0)=(\beta_0X'+\beta X)(L)=0$, has a complete real orthogonal eigenbasis $(X_n)$ of $L^2(0,L)$. Assume $\lambda_n\ge0$ for every $n$; the eigenfunctions need not have unit norm. Let $u$ be a bounded real harmonic solution, $C^2$ up to the two sides on compact positive-height slabs, with trace $u(\cdot,y)\to g$ in $L^2(0,L)$ as $y\downarrow0$. At each $y>0$ its transverse expansion in $L^2(0,L)$ is

$$u(\cdot,y)=\sum_n A_n e^{-\sqrt{\lambda_n}\,y}X_n,\qquad A_n=\frac{\int_0^L g(x)X_n(x)\,dx}{\int_0^L X_n(x)^2\,dx}.$$

In particular a zero-mode coefficient is carried unchanged from the finite edge; it is not discarded along with the growing height factors.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Height factors for bounded separated half-strip modes](height-factors-for-bounded-separated-half-strip-modes.md): Ivrii retains the bounded height factor for each mode. At the finite edge the factors equal one, so orthogonality in the expansion of $g$ gives $\langle g,X_n\rangle=A_n\|X_n\|_2^2$. The next three inputs give an independent verification for an existing solution with the stated slab regularity and norm trace.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): for each $n$, differentiate $a_n(y)=\int u(x,y)X_n(x)\,dx/\|X_n\|_2^2$ twice on compact positive-height slabs. The harmonic equation changes the integrand $u_{yy}$ into $-u_{xx}$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of $u_x X_n-u X_n'$ on $[0,L]$. Both endpoint values are zero: at each end the two boundary trace pairs lie in the same one-dimensional kernel. Thus $a_n''=\lambda_n a_n$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): boundedness of $u$ bounds each $a_n(y)$ uniformly in $y$, and the norm trace gives $\lim_{y\downarrow0}a_n(y)=\langle g,X_n\rangle/\|X_n\|_2^2$ by continuity of that coefficient functional.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=226), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.3, (6.2.18)–(6.2.25), pp. 215–216, and inclusion of zero eigenvalues in Remark 6.2.2(a), p. 216. Ivrii obtains (6.2.25) by expanding the finite-edge datum in the transverse eigenfunctions. Differentiating slice coefficients and canceling the endpoint Wronskians above is an independent verification, not the proof printed in §6.2.3.
