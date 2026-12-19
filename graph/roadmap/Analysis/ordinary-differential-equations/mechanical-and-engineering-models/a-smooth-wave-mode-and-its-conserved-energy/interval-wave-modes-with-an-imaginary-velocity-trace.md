# Interval wave modes with an imaginary velocity term at one endpoint

Let $c,L>0$ and $\alpha\in\mathbb R$. Consider the complex wave equation $u_{tt}=c^2u_{xx}$ on $0<x<L$, with $u_x(0,t)=0$ and $u_x(L,t)+i\alpha u_t(L,t)=0$. A separated product $u(x,t)=X(x)T(t)$ has complex-valued $X\in C^2([0,L])$ and $T\in C^2(\mathbb R)$; it is a solution when the equation holds for $0<x<L$ and all real $t$ and both endpoint conditions hold for all real $t$. Use the time convention $e^{-ickt}$. All solutions $u(x,t)=X(x)e^{-ickt}$ with $X\not\equiv0$ and nonzero frequency $k\in\mathbb C$ are, up to nonzero constant multiples,

$$u(x,t)=\cos(kx)e^{-ickt},\qquad k=\frac{n\pi+\arctan(\alpha c)}{L},\quad n\in\mathbb Z,\ k\ne0.$$

The zero-frequency stationary mode is constant for every $\alpha$. For $\alpha\ne0$ these nonzero-frequency modes and the constant exhaust, up to nonzero constant multiples, the nontrivial separated products $X(x)T(t)$ that are solutions. For $\alpha=0$ both ends are Neumann: for a fixed positive spatial frequency $k=n\pi/L$ the time factor can be any combination of $e^{ickt}$ and $e^{-ickt}$; for the constant spatial profile it can be affine in time.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

A good expansion links:

- the general complex-valued solution on an interval of $y''=-\mu^2y$ for $\mu\in\mathbb C\setminus\{0\}$, and of $y''=0$;
- the solution set of $\sin z=\beta\cos z$ for complex $z$ and real $\beta$: exactly $z\in\arctan\beta+\pi\mathbb Z$;
- the separation step: for a nontrivial separated product solving $u_{tt}=c^2u_{xx}$ there is $k\in\mathbb C$ with $X''=-k^2X$ and $T''=-c^2k^2T$;
- the linear independence of $e^{-ickt}$ and $e^{ickt}$ for $k\ne0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=152), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to Sections 4.1 and 4.2, Problem 9, printed p. 142, for the setting: the wave equation on an interval with a Neumann condition at the left end and the condition $u_x+i\alpha u_t=0$, $\alpha$ real, at the right end. The main result is derived here.
