# Benamou–Brenier–Cullen optimal-transport formulation of the semigeostrophic equations

Under Cullen's convexity stability principle, the three-dimensional semigeostrophic equations are equivalent to a transport equation in geostrophic coordinates coupled to an optimal-transport (Monge–Ampère) problem, and this dual problem has global-in-time weak solutions.

Let $\Omega\subset\mathbb{R}^3$ be a bounded open set, scaled so that $f=1$. Consider the incompressible Boussinesq semigeostrophic equations in $\Omega$, with velocity $\mathbf{u}$, geopotential $\phi$, $\nabla\cdot\mathbf{u}=0$, and $\mathbf{u}\cdot\mathbf{n}=0$ on $\partial\Omega$. Introduce the generalized potential and the geostrophic coordinates

$$
P(\mathbf{x},t)=\tfrac12\big(x_1^2+x_2^2\big)+\phi(\mathbf{x},t),\qquad \mathbf{X}=\nabla P=\big(x_1+v_g,\ x_2-u_g,\ b\big),
$$

where $(u_g,v_g)=(-\partial_2\phi,\partial_1\phi)$ and $b=\partial_3\phi$. With $J(a_1,a_2,a_3)=(-a_2,a_1,0)$, the semigeostrophic system reads

$$
\frac{D}{Dt}\nabla P=J\big(\nabla P-\mathbf{x}\big),\qquad \frac{D}{Dt}=\partial_t+\mathbf{u}\cdot\nabla.
$$

Cullen's stability principle requires $P(\cdot,t)$ to be convex on $\Omega$.

1. (Equivalence.) Let $\nu_t=(\nabla P_t)_\#\big(\mathcal{L}^3|_\Omega\big)$ be the push-forward of Lebesgue measure on $\Omega$, and let $P_t^*$ be the Legendre transform of $P_t$. For smooth solutions with $D^2P_t$ positive definite, the system is equivalent to the dual problem

    $$
    \partial_t\nu+\nabla_{\mathbf{X}}\cdot\big(\nu\,\mathbf{w}\big)=0,\qquad \mathbf{w}(\mathbf{X},t)=J\big(\mathbf{X}-\nabla P_t^*(\mathbf{X})\big),
    $$

    $$
    \det D^2P_t^*=\nu_t,\qquad \nabla P_t^*(\mathbf{X})\in\overline{\Omega}.
    $$

    The second line is the second boundary-value problem for the Monge–Ampère equation. Its convex solution is the Brenier optimal map for quadratic cost that carries $\nu_t$ to $\mathcal{L}^3|_\Omega$. The field $\mathbf{w}$ is divergence-free and bounded on bounded sets.

2. (Global weak existence.) Let $\nu_0$ be a compactly supported probability density on $\mathbb{R}^3$ (normalizing $|\Omega|=1$) that lies in $L^p(\mathbb{R}^3)$ for some $p>1$. Then for every $T>0$ the dual problem has a weak solution on $[0,T]$ with $\nu\in L^\infty(0,T;L^p(\mathbb{R}^3))$, compact support uniform in time, and $P_t^*$ convex for all $t$.

## Expansion

This page is not ready because the statement packages several large components that need their own pages first:

- Brenier's polar factorization theorem and the existence and uniqueness of convex solutions to the second boundary-value problem for the Monge–Ampère equation.
- Weak stability of optimal maps under weak convergence of measures, which is used to pass to the limit in the nonlinear velocity $J(\mathbf{X}-\nabla P^*)$.
- Compactness of time-discretized or regularized transport by divergence-free bounded fields, with $L^p$ bounds propagated along the flow.
- The rigorous change of variables between physical and dual space, including how to recover a physical-space Lagrangian solution from a dual solution.

## Depends on

- [Hoskins–Bretherton semigeostrophic frontogenesis](hoskins-bretherton-semigeostrophic-frontogenesis.md)
- [Off the equator, geostrophic balance determines the velocity](../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Hoskins–Bretherton semigeostrophic frontogenesis](hoskins-bretherton-semigeostrophic-frontogenesis.md)

## Sources

- M. J. P. Cullen and R. J. Purser, An extended Lagrangian theory of semi-geostrophic frontogenesis, *Journal of the Atmospheric Sciences* 41 (1984), no. 9, pp. 1477-1497, [DOI:10.1175/1520-0469(1984)041<1477:aeltos>2.0.co;2](https://doi.org/10.1175/1520-0469(1984)041<1477:aeltos>2.0.co;2), at the sections that set up the three-dimensional geostrophic-coordinate formulation and the convexity condition on the modified pressure, for the preamble and item 1 (not read; unverified).
- J.-D. Benamou and Y. Brenier, Weak existence for the semigeostrophic equations formulated as a coupled Monge–Ampère/transport problem, *SIAM Journal on Applied Mathematics* 58 (1998), no. 5, pp. 1450-1461, [DOI:10.1137/s0036139995294111](https://doi.org/10.1137/s0036139995294111), at the abstract, the section deriving the coupled Monge–Ampère/transport formulation, and the main existence theorem for compactly supported $L^p$ initial densities with $p>1$, for items 1 and 2 (not read; unverified).
