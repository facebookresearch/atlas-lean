# Spatial primitives for two forced wave equations on the line

Let $c>0$ and let $f$ be continuously differentiable on $\mathbb R$. Consider $u_{tt}-c^2u_{xx}=h(x,t)$ on the whole line with $u(x,0)=u_t(x,0)=0$. For each of the following sources, the unique classical solution at every real time $t$ is given by spatial translates of a primitive $F$:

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

- [Classical solution of the Cauchy problem for the wave equation on the line](../classical-solution-of-the-wave-equation-on-the-line.md): a classical solution satisfies the equation pointwise with continuous derivatives through second order and the two stated traces at time zero.

## Proof depends on

- [Duhamel's formula for the forced wave equation on the line](../duhamel-s-formula-for-the-forced-wave-equation-on-the-line.md): scaling the spatial coordinate in the unit-speed Duhamel formula gives $(2c)^{-1}\int_0^t\int_{x-c(t-s)}^{x+c(t-s)} h(y,s)\,dy\,ds$ and uniqueness. Both integrals are oriented, so this also holds for $t<0$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $f=F^{\prime\prime}$ the inner integral is $F^\prime(x+c(t-s))-F^\prime(x-c(t-s))$. Set $r=t-s$ and integrate to obtain the first expression. In the second case the remaining integral is $(2c)^{-1}\int_0^t(t-r)[F^{\prime\prime}(x+cr)-F^{\prime\prime}(x-cr)]\,dr$. The bracket is $c^{-1}\,d[F^\prime(x+cr)+F^\prime(x-cr)]/dr$. Integration by parts gives the boundary term $-2tF^\prime(x)$ inside the resulting factor $1/(2c^2)$, and integrating the two remaining translates gives $[F(x+ct)-F(x-ct)]/c$. Adding an affine polynomial to the first primitive or a polynomial of degree at most two to the second leaves its numerator unchanged.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=69), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.4, Problem 1(a)–(b), printed pp. 58–59 (the two sources and the primitive assumptions are on p. 59). Solving the two zero-data wave equations using spatial primitives is posed as an exercise in Problem 1(a)–(b), printed pp. 58–59. See also (2.4.11) and Remark 2.4.1 on printed p. 56 for the characteristic-triangle formula at either sign of time.
