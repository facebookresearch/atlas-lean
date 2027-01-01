# Interval wave modes with an imaginary velocity term at one endpoint

Let $c,L>0$ and $\alpha\in\mathbb R$. Consider the complex wave equation $u_{tt}=c^2u_{xx}$ on $0<x<L$, with $u_x(0,t)=0$ and $u_x(L,t)+i\alpha u_t(L,t)=0$. A separated product $u(x,t)=X(x)T(t)$ has complex-valued $X\in C^2([0,L])$ and $T\in C^2(\mathbb R)$; it is a solution when the equation holds for $0<x<L$ and all real $t$ and both endpoint conditions hold for all real $t$. Use the time convention $e^{-ickt}$. All solutions $u(x,t)=X(x)e^{-ickt}$ with $X\not\equiv0$ and nonzero frequency $k\in\mathbb C$ are, up to nonzero constant multiples,

$$u(x,t)=\cos(kx)e^{-ickt},\qquad k=\frac{n\pi+\arctan(\alpha c)}{L},\quad n\in\mathbb Z,\ k\ne0.$$

The zero-frequency stationary mode is constant for every $\alpha$. For $\alpha\ne0$ these nonzero-frequency modes and the constant exhaust, up to nonzero constant multiples, the nontrivial separated products $X(x)T(t)$ that are solutions. For $\alpha=0$ both ends are Neumann: for a fixed positive spatial frequency $k=n\pi/L$ the time factor can be any combination of $e^{ickt}$ and $e^{-ickt}$; for the constant spatial profile it can be affine in time.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Separated solutions of the one-dimensional wave equation](separation-of-variables-for-the-wave-equation.md), for $X''=-k^2X$ and $T''=-c^2k^2T$
- [Complex-valued solutions of y'' = −k²y on an open interval](../../linear-systems-and-fundamental-matrices/complex-solutions-of-the-harmonic-equation.md), for both factors and for the linear independence of $e^{-ickt}$ and $e^{ickt}$
- [Complex solutions of sin z = β cos z for real β](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/sine-equal-to-a-real-multiple-of-cosine.md), for the frequencies
- [Sum of squares of complex sine and cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md), for the case of two time exponentials
- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

The four steps that the Expansion named have pages of their own, listed under Proof depends on; the separation step and the linear independence of the two time exponentials are on the first two. No further steps need pages.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=152), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to Sections 4.1 and 4.2, Problem 9, printed p. 142, for the setting: the wave equation on an interval with a Neumann condition at the left end and the condition $u_x+i\alpha u_t=0$, $\alpha$ real, at the right end. The main result is derived here.
