# Spatial primitives for two forced wave equations on the line

Let $c>0$ and let $f$ be continuously differentiable on $\mathbb R$. This page writes points of $\mathbb R^2$ as $(x,t)$, position first and time second. Consider $u_{tt}-c^2u_{xx}=h(x,t)$ on the whole line with $u(x,0)=u_t(x,0)=0$. A classical solution of this problem is a twice continuously differentiable function $u$ on $\mathbb R^2$ that satisfies the equation at every point $(x,t)\in\mathbb R^2$, negative times included, and has $u(x,0)=u_t(x,0)=0$ for every $x\in\mathbb R$. For each of the following sources, the unique classical solution at every real time $t$ is given by spatial translates of a primitive $F$:

- If $h(x,t)=f(x)$ and $F''=f$, then

$$
u(x,t)=\frac{F(x+ct)+F(x-ct)-2F(x)}{2c^2}.
$$

- If $h(x,t)=t f(x)$ and $F^{\prime\prime\prime}=f$, then

$$
u(x,t)=\frac{F(x+ct)-F(x-ct)-2ctF'(x)}{2c^3}.
$$

Neither formula depends on the choice of primitive.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../classical-solution-of-the-wave-equation-on-the-line.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.4, Problem 1(a)–(b), printed pp. 58–59, for the two sources and the primitive assumptions (on p. 59).

The main result is derived here.
