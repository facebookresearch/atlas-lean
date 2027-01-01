# Separated solutions of the one-dimensional wave equation

Let $c>0$ and $L>0$. Let $X:[0,L]\to\mathbb C$ be continuous and twice differentiable on $(0,L)$, and let $T:\mathbb R\to\mathbb C$ be twice differentiable, with neither function identically zero. Suppose that $u(x,t)=X(x)T(t)$ solves $u_{tt}=c^2u_{xx}$, that is,

$$
X(x)\,T''(t)=c^2X''(x)\,T(t)\qquad(0<x<L,\ t\in\mathbb R).
$$

Then there is a $\mu\in\mathbb C$ with $X''=\mu X$ on $(0,L)$ and $T''=c^2\mu T$ on $\mathbb R$. Writing $\mu=-k^2$ with $k\in\mathbb C$, the spatial factor solves $X''=-k^2X$ and the time factor solves $T''=-c^2k^2T$.

## Depends on

- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md), for the first and second derivatives of $X$ and $T$; they need not be continuous

## Proof depends on

- [Principal complex square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-complex-square-root/selecting-the-half-power.md), for a $k$ with $k^2=-\mu$

## Expansion

- Source check: compare with Section 4.1 of the source below.

## Sources

- V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021, <https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf>, Section 4.1, for separation of variables, as background. The statement in this form and its proof are derived here.
