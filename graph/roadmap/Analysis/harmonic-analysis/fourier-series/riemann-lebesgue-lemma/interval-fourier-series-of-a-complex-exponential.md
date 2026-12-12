# Interval Fourier coefficients of a complex exponential

Fix $L>0$ and $z\in\mathbb C$. Expand $e^{zx}$ on $(-L,L)$ in the modes $e^{i\pi n x/L}$, $n\in\mathbb Z$, using the $2L$-periodic extension. If $z\notin (i\pi/L)\mathbb Z$, its Fourier coefficients are

$$c_n=\frac{(-1)^n\sinh(Lz)}{Lz-i\pi n}.$$

If $z=i\pi m/L$ with $m\in\mathbb Z$, the expansion instead consists of the single mode $m$: $c_m=1$ and every other coefficient vanishes. In both cases the symmetric partial sums converge to $e^{zx}$ for $-L<x<L$ and to $\cosh(Lz)$ at both endpoints. The endpoint value is the average of the two traces, independent of the value assigned to the periodic extension at the seam.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md): after rescaling $x$ to $\pi x/L$, the period becomes $2\pi$ and the endpoints of the interval represent the same point.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the normalized coefficient is $(2L)^{-1}\int_{-L}^L e^{(z-i\pi n/L)x}\,dx$. Unless the exponent coefficient is zero, divide the endpoint difference by $2L(z-i\pi n/L)$; both endpoint phase factors equal $(-1)^n$. If $z=i\pi m/L$, the integrand at $n=m$ is one and all other integrals vanish. The zeros of $\sinh(Lz)$ occur precisely at these lattice parameters.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../convergence-of-fourier-series/dirichlet-pointwise-convergence.md): the rescaled periodic profile is smooth on the open period with finite one-sided limits and bounded variation on a period (its derivative is bounded on the closed interval before periodizing, and there is at most one jump). Dirichlet–Jordan therefore gives the stated interior limit and the endpoint value $(e^{Lz}+e^{-Lz})/2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=173), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Sections 4.3–4.5, Problem 1(a), printed p. 163. Computing the full series and finding the exceptional parameters is posed as an exercise in part (a). The complex coefficient convention and the symmetric endpoint sum follow (4.5.18)–(4.5.19), p. 162, and (4.5.23), p. 163.
