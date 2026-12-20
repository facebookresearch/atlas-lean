# Interval Fourier coefficients of a complex exponential

Fix $L>0$ and $z\in\mathbb C$. Expand $e^{zx}$ on $(-L,L)$ in the modes $e^{i\pi n x/L}$, $n\in\mathbb Z$, using the $2L$-periodic extension, with Fourier coefficients $c_n=(2L)^{-1}\int_{-L}^{L}e^{zx}e^{-i\pi nx/L}\,dx$ and symmetric partial sums $S_N(x)=\sum_{|n|\le N}c_ne^{i\pi nx/L}$. If $z\notin (i\pi/L)\mathbb Z$, the coefficients are

$$c_n=\frac{(-1)^n\sinh(Lz)}{Lz-i\pi n}.$$

If $z=i\pi m/L$ with $m\in\mathbb Z$, the expansion instead consists of the single mode $m$: $c_m=1$ and every other coefficient vanishes. In both cases the symmetric partial sums converge to $e^{zx}$ for $-L<x<L$ and to $\cosh(Lz)$ at both endpoints. The endpoint value is the average of the two traces, independent of the value assigned to the periodic extension at the seam.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../convergence-of-fourier-series/dirichlet-pointwise-convergence.md)

## Expansion

A good expansion links:

- A definition page for the complex Fourier coefficients and symmetric partial sums of a $2L$-periodic function on $(-L,L)$ (Ivrii, (4.5.18)–(4.5.19), p. 162, and (4.5.23), p. 163).
- A page for the integral $\int_{-L}^{L}e^{wx}\,dx$, equal to $(e^{wL}-e^{-wL})/w$ for complex $w\ne0$ and to $2L$ for $w=0$.
- A page for rescaling a $2L$-periodic function to a $2\pi$-periodic one: the coefficients and symmetric partial sums correspond under $x=Lt/\pi$.
- A page stating that a $C^1$ function on a closed interval has bounded variation, and still has after its value at finitely many points is changed.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the coefficient integrals.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../convergence-of-fourier-series/dirichlet-pointwise-convergence.md), for the limits of the partial sums inside the interval and at the endpoints.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=173), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Sections 4.3–4.5, Problem 1(a), printed p. 163, for the setting: the full Fourier series of $e^{zx}$, $z\in\mathbb C$, on a symmetric interval; the complex modes and coefficients follow (4.5.18)–(4.5.19), p. 162, and the symmetric partial sums (4.5.23), p. 163. The main result, the coefficients in both cases and the limits of the partial sums, is derived here.
