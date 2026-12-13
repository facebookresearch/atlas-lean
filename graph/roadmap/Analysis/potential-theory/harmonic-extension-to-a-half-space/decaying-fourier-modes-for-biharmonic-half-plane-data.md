# Two trace problems for decaying biharmonic modes on the half-plane

Let $f,g$ be Schwartz functions on the real line, with angular Fourier transforms $F(k)=\int_{\mathbb R}e^{-ikx}f(x)\,dx$ and $G$ defined likewise from $g$. Take $s=|k|$. Seek a solution of $\Delta^2 u=0$ for $y>0$, where $\Delta=\partial_x^2+\partial_y^2$, by inverting the modes decaying as $y\to\infty$ for each $k\ne0$:

$$u(x,y)=\frac1{2\pi}\int_{\mathbb R}e^{ikx}(A(k)+yB(k))e^{-sy}\,dk.$$

For the two pairs of traces at $y=0$, the coefficients at $k\ne0$ are:

- $u=f,\ u_y=g$: $A=F$ and $B=G+sF$.
- $u_{yy}=f,\ \partial_y\Delta u=g$: $A=F/s^2+G/s^3$ and $B=G/(2s^2)$.

In the first case $A,B\in L^1(\mathbb R)$ for all the stated data. In the second case they both belong to $L^1$ exactly when $F(0)=F'(0)=0$ and $G(0)=G'(0)=G''(0)=0$. Whenever these integrability conditions hold, the displayed integral gives a classical solution with the specified traces. This is a criterion for the two coefficients to be ordinary integrable functions; no assertion is made here about distributional solvability when the criterion fails.

## Depends on

- [The Euclidean plane](r2.md): the upper half-plane has coordinates $(x,y)$, and the traces here use differentiation in the increasing $y$ direction.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): Schwartz data have Schwartz transforms, also after rescaling the Fourier frequency. Thus all possible failures of integrability in the formulas for the coefficients occur near zero.

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): for fixed $k\ne0$ the equation is $(\partial_y^2-s^2)^2v=0$. The four independent functions $e^{sy},ye^{sy},e^{-sy},ye^{-sy}$ span its solutions by uniqueness for the four-dimensional initial-value system (real and imaginary parts separately). Only the last two decay. For $v=(A+yB)e^{-sy}$ the first trace pair is $(A,B-sA)$ and the second is $(s^2A-2sB,2s^2B)$, since $(\partial_y^2-s^2)v=-2sBe^{-sy}$. Solving the pairs gives the formulas.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): near zero use Taylor expansion with bounded remainders (integrate the successive derivatives). Integrability of $G/s^2$ requires $G(0)=G^\prime(0)=0$. Then the numerator $sF+G$ of $A$ first requires $F(0)=0$: otherwise division by $s^3$ leaves a nonintegrable term of order $s^{-2}$. The coefficients of $k^2$ in that numerator on the positive and negative sides are respectively $F^\prime(0)+G^{\prime\prime}(0)/2$ and $-F^\prime(0)+G^{\prime\prime}(0)/2$. Each must vanish to avoid a logarithmically divergent absolute integral. Conversely these vanishings make $sF+G=O(s^3)$ and $G=O(s^3)$, so both coefficients are locally bounded.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): near zero the integrability of $A,B$ suffices for differentiation in the horizontal and vertical variables: each derivative adds only nonnegative powers of $s$ or $k$ and factors bounded on compact $y$ intervals in $[0,\infty)$. At infinity all polynomially weighted coefficients are integrable. Apply dominated differentiation successively for $y>0$; the same majorants give continuous one-sided traces at zero, by dominated convergence.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): invert in the horizontal variable, changing from cyclic to angular frequency to obtain the factor $1/(2\pi)$. The mode equation then gives the PDE and the computed traces invert to $f,g$. The value assigned to either coefficient at one frequency has no effect.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The two Fourier boundary problems are posed as an exercise in the Problems to §5.3, Problem 4(a–b), printed p. 206. The decaying-mode and integrable-coefficient class above specifies the meaning of the Fourier integral and of the compatibility test.
