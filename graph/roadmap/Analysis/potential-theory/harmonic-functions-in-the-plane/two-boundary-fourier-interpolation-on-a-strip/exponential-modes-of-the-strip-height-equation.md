# Exponential modes of the strip height equation

Fix a strip height $b>0$ and a nonzero tangential frequency $\xi\in\mathbb R$. Put $k=|\xi|$. Let $U:[0,b]\to\mathbb C$ be continuous on $[0,b]$ and twice differentiable on $(0,b)$. Suppose it satisfies the transformed Laplace equation

$$
U''(y)-k^2U(y)=0\qquad (0<y<b).
$$

The characteristic equation $r^2-k^2=0$ has two distinct roots, $-k$ and $k$. There are constants $A,B\in\mathbb C$ such that

$$
U(y)=A e^{-ky}+B e^{ky}\qquad (0\le y\le b).
$$

On the finite height interval, both exponentials enter the boundary conditions at $y=0$ and $y=b$.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)
- [Characteristic polynomial at the driving exponent](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/polynomial-forcing-and-characteristic-roots/characteristic-polynomial-at-the-driving-exponent.md)
- [Exp Solution](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md)

## Proof depends on

- [Derivative of the exponential curve in a Banach algebra](../../../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): initial-value uniqueness on compact subintervals of $(0,b)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=210), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 18 December 2026), §5.3.3, p. 200, (5.3.15), (5.3.17) and the characteristic roots immediately below; §5.3.5, p. 202, (5.3.17) on the strip and the two endpoint equations (5.3.29)–(5.3.30).
- For the tangential transform and its differentiation rule: Ivrii, §5.1.2, Definition 5.1.1(a), (FT), p. 177, and §5.2.1, Theorem 5.2.3(iii), pp. 185–186. See also Mathlib, [Real.fourier_iteratedDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransformDeriv.lean#L821 "Real.fourier_iteratedDeriv"), in Mathlib's frequency convention and under its differentiability and integrability hypotheses.
