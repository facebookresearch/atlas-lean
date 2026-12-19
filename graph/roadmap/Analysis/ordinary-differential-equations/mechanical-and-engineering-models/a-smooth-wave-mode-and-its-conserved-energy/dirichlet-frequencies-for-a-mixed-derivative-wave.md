# Dirichlet frequencies for a wave equation with a mixed derivative

For $a\in\mathbb R$, consider the scalar equation $u_{tt}-2a u_{tx}-u_{xx}=0$ on $0<x<\pi$, $t\in\mathbb R$, with $u(0,t)=u(\pi,t)=0$ for all $t$. A nonzero classical solution of the form $u(x,t)=e^{ikt}X(x)$, with $k\in\mathbb C$ and a complex-valued profile $X\in C^2([0,\pi])$, exists exactly for the frequencies

$$
k=\pm\frac{n}{\sqrt{1+a^2}},\qquad n=1,2,\ldots.
$$

For each signed frequency the spatial profiles form a complex line. The corresponding waves are $C e^{ik(t-ax)}\sin(nx)$, $C\in\mathbb C$. There is no zero-frequency mode. This classifies time-harmonic scalar modes, not expansions of arbitrary initial data.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md)

## Expansion

A good expansion links:

- uniqueness for $Z''=-\lambda Z$ with $Z(0)=Z'(0)=0$, for complex $\lambda$ and complex-valued $Z\in C^2([0,\pi])$;
- the zeros of the complex sine: $\sin w=0$ exactly for $w\in\pi\mathbb Z$;
- the Dirichlet problem $Y''+\lambda Y=0$, $Y(0)=Y(\pi)=0$, for complex $\lambda$ and complex-valued $Y$: nonzero solutions exactly for $\lambda=n^2$, $n\ge1$, spanned by $\sin(nx)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=252), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.1, printed pp. 242–243. Equations (6.B.1)–(6.B.5) give the wave equation and its scalar frequency problem; the exponential spatial factor is used in (6.B.9). The main result is derived here.
