# Planner growth factor with a Pareto productivity distribution

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md) with $u(Y) = Y^{1-\gamma}/(1 - \gamma)$, consider a planner who
each period picks a factor $g \ge 1$: firms with productivity below $gm$, where $m = \min\operatorname{supp}F$, imitate (each copies a
producer drawn from $F$ conditional on $z \ge gm$), the others produce, and the representative consumer consumes
$\int_{gm}^\infty z\,dF(z)$. Next period's distribution is $F'(z) = [F(z) - F(gm)]/[1 - F(gm)]$ for $z \ge gm$. If $F$ is Pareto,
$F(z) = 1 - (m/z)^\alpha$ on $[m, \infty)$ with $\alpha > 1$, then $F'$ is Pareto with the same $\alpha$ and minimum $gm$, consumption is
$[\alpha/(\alpha - 1)]\,g^{1-\alpha}m$, and the planner's Bellman equation in the state $m > 0$ is

$$U(m) = \max_{g \ge 1}\Bigl\{\frac{1}{1 - \gamma}\Bigl(\frac{\alpha}{\alpha - 1}\,g^{1-\alpha}m\Bigr)^{1-\gamma} + \beta\,U(gm)\Bigr\}.$$

Suppose $\gamma > 1$, $\alpha > \gamma/(\gamma - 1)$ and $(\alpha - 1)/\alpha < \beta < 1$, and put

$$g_{fb} = \Bigl(\frac{\beta\alpha}{\alpha - 1}\Bigr)^{1/(\gamma-1)},\qquad Q = \Bigl(\frac{\alpha}{\alpha - 1}\Bigr)^{1-\gamma},\qquad A = \frac{(\alpha - 1)\,Q\,g_{fb}^{\alpha(\gamma-1)}}{\beta(\gamma - 1)} .$$

1. $g_{fb} > 1$, and $U(m) = -Am^{1-\gamma}$ solves the Bellman equation for every $m > 0$.
2. For every $m > 0$ the maximum in the Bellman equation, with this $U$, is attained exactly at $g = g_{fb}$; so the planner's
   growth factor is constant and does not depend on $m$.

3. $g_{fb}$ exceeds the growth factor $g_{ce} = (\beta\alpha/(\alpha - 1))^{1/(\gamma-1+\alpha)}$ of the
   [balanced-growth competitive equilibrium](balanced-growth-with-pareto-productivity.md):

    $$\frac{g_{fb}}{g_{ce}} = \Bigl(\frac{\beta\alpha}{\alpha - 1}\Bigr)^{\alpha/[(\gamma-1)(\gamma-1+\alpha)]} > 1 ,$$

    since $\beta\alpha/(\alpha - 1) > 1$ and the exponent is positive.

*Proof.* For the Pareto $F$, $F(z) - F(gm) = (m/gm)^\alpha - (m/z)^\alpha$ and $1 - F(gm) = g^{-\alpha}$, so $F'(z) = 1 - (gm/z)^\alpha$; and

$$\int_{gm}^\infty z\,\alpha m^\alpha z^{-\alpha-1}\,dz = [\alpha/(\alpha - 1)]\,m^\alpha(gm)^{1-\alpha}.$$

Write $e = (\alpha - 1)(\gamma - 1) > 0$. With
$U(m) = -Am^{1-\gamma}$ and after dividing by $m^{1-\gamma} > 0$, the Bellman equation says $-A = \max_{g\ge1}\Phi(g)$, where
$\Phi(g) = Qg^e/(1 - \gamma) - \beta Ag^{1-\gamma}$. Since $e - 1 = \alpha(\gamma - 1) - \gamma$ and $\beta A(\gamma - 1) = (\alpha - 1)Qg_{fb}^{\alpha(\gamma-1)}$,

$$\Phi'(g) = -(\alpha - 1)Qg^{e-1} + \beta A(\gamma - 1)g^{-\gamma} = (\alpha - 1)Q\,g^{-\gamma}\bigl(g_{fb}^{\alpha(\gamma-1)} - g^{\alpha(\gamma-1)}\bigr),$$

which is positive for $g < g_{fb}$ and negative for $g > g_{fb}$. As $\beta\alpha/(\alpha - 1) > 1$ and $\gamma > 1$, $g_{fb} > 1$, so on $[1, \infty)$
the maximum of $\Phi$ is attained exactly at $g_{fb}$. Using $\beta Ag_{fb}^{1-\gamma} = (\alpha - 1)Qg_{fb}^{e}/(\gamma - 1)$, which follows from
$\alpha(\gamma - 1) + 1 - \gamma = e$,

$$\Phi(g_{fb}) = -\frac{Qg_{fb}^e}{\gamma - 1} - \frac{(\alpha - 1)Qg_{fb}^e}{\gamma - 1} = -\frac{\alpha Qg_{fb}^e}{\gamma - 1},$$

and this equals $-A$ because

$$g_{fb}^{\alpha(\gamma-1)-e} = g_{fb}^{\gamma-1} = \beta\alpha/(\alpha - 1) .$$

This proves parts 1 and 2. Part 3: the base
$\beta\alpha/(\alpha - 1)$ exceeds $1$ and

$$1/(\gamma - 1) - 1/(\gamma - 1 + \alpha) = \alpha/[(\gamma - 1)(\gamma - 1 + \alpha)] > 0.$$

$\square$

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)
- [Balanced growth with a Pareto productivity distribution](balanced-growth-with-pareto-productivity.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section III: the planner problem (20), Proposition 3 and equation (22);
    - Appendix A: solution to the planner problem, equations (A1)–(A7).
