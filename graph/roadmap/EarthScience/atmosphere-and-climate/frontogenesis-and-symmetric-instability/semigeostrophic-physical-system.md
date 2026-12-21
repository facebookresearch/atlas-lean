# Cullen–Purser stability and the physical semigeostrophic system

Consider an incompressible Boussinesq fluid in a bounded open set $\Omega\subset\mathbb R^3$ with a rigid boundary. Take the Coriolis parameter to be one. Write $x=(x_1,x_2,x_3)$ for physical position, $u(t,x)$ for the full velocity and $\phi(t,x)$ for the pressure potential. The geostrophic horizontal velocity is $(u_g,v_g)=(-\partial_2\phi,\partial_1\phi)$ and the buoyancy variable is $b=\partial_3\phi$ (the negative of the density variable in Cullen and Feldman).

The modified pressure $P$ and the geostrophic coordinates $X$ are

$$
P(t,x)=\tfrac12(x_1^2+x_2^2)+\phi(t,x),\qquad
X(t,x)=\nabla_x P(t,x)=(x_1+v_g,x_2-u_g,b).
$$

For a prescribed initial modified pressure $P_0$ and time horizon $T>0$, the physical system in these variables is

$$
(\partial_t+u\cdot\nabla_x)X=J(X-x),\qquad
\nabla_x\cdot u=0,\qquad J(a_1,a_2,a_3)=(-a_2,a_1,0)
$$

on $(0,T)\times\Omega$, with $P(0,\cdot)=P_0$ and no normal flow, $u\cdot n=0$, on the boundary in the classical setting with outward unit normal $n$.

The Cullen–Purser stability condition is convexity of $P_t=P(t,\cdot)$ at every time. On a nonconvex open set this means restriction of a convex function on $\mathbb R^3$ allowed to take $+\infty$ outside $\Omega$.

## Depends on

- [Geostrophic balance and horizontal velocity](../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

None.

## Sources

- M. Feldman and A. Tudorascu, [*On Lagrangian solutions for the semi-geostrophic system with singular initial data*](https://people.math.wisc.edu/~mfeldman2/lpubl/semigeo-sing.pdf), SIAM J. Math. Anal. 45 (2013), 1616–1640, author's copy of 8 January 2013, §1, pp. 1–2, opening paragraph and (1), for the Boussinesq model and stability assumption.
- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, §2.1, pp. 1–2, (2.1)–(2.3) and the paragraph after (2.8).
- M. Feldman and A. Tudorascu, [*The semi-geostrophic system: weak-strong uniqueness under uniform convexity*](https://people.math.wisc.edu/~mfeldman2/lpubl/sg-uniqueness09-2017.pdf), Calc. Var. Partial Differential Equations 56 (2017), article 158, author's copy, p. 1, (1.1) and the stability condition, and p. 4 just before Definition 2.1 for convexity on open sets.
