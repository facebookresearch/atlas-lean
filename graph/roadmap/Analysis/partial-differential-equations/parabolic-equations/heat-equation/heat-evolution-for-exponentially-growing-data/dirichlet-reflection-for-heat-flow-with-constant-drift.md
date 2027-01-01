# Dirichlet reflection for heat flow with constant drift

Let $k>0$, $c\in\mathbb R$, $a=c/(2k)$ and $G_t(s)=(4\pi kt)^{-1/2}e^{-s^2/(4kt)}$. For the equation $u_t+c u_x=k u_{xx}$ on $x>0$ with $u(0,t)=0$ and initial value $g$, a Dirichlet solution for $t>0$ is

$$u(x,t)=e^{ax-ka^2t}\int_0^\infty [G_t(x-y)-G_t(x+y)]e^{-ay}g(y)\,dy.$$

Sufficient data for this formula are continuous bounded real $g$ on the closed half-line with $g(0)=0$. On $0<x<L$ with homogeneous Dirichlet values at both ends, take continuous real $g$ with $g(0)=g(L)=0$. Let $H$ be the odd $2L$-periodic extension of $y\mapsto e^{-ay}g(y)$ from $[0,L]$. The corresponding formula is

$$u(x,t)=e^{ax-ka^2t}\int_{\mathbb R}G_t(x-y)H(y)\,dy.$$

In contrast, a homogeneous Neumann condition on $u$ becomes $v_x+av=0$ for the heat variable $v=e^{-ax+ka^2t}u$. Except in the drift-free case, direct even reflection of $v$ implements a different condition.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)

## Proof depends on

- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Time derivative of the time-scaled heat solution for exponentially growing data](heat-solution-has-deriv-at-time-scaled-o.md)
- [The time-scaled heat solution is smooth for exponentially growing data](heat-solution-cont-diff-on-scaled-of-exp.md)
- [Initial trace of the time-scaled heat solution for exponentially growing data](heat-solution-tendsto-zero-scaled-of-exp.md)

## Expansion

A good expansion links:

- a page for the constant-drift diffusion equation $u_t+cu_x=ku_{xx}$;
- the substitution $u=e^{ax-ka^2t}v$ with $a=c/(2k)$, under which $u$ solves that equation exactly when $v$ solves $v_t=kv_{xx}$;
- odd reflection for the heat equation on the half-line: the heat convolution of odd continuous bounded data vanishes at $x=0$;
- odd $2L$-periodic reflection for the heat equation on $(0,L)$: the heat convolution of such data vanishes at $x=0$ and $x=L$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 3, Problem 6(c–e), printed pp. 122–123, with drift equation (7) on p. 122, for the setting: the equation $u_t+cu_x=ku_{xx}$ with homogeneous Dirichlet conditions on a half-line or an interval. The main result is derived here.
