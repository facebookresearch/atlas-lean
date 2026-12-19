# Hansen–Day optimal epidemic control with limited resources

When vaccination or isolation is limited by a maximal rate and a total resource budget, the policy minimizing epidemic size uses maximal effort: vaccination from the outset until the budget is spent, and isolation on a single interval ending when the budget is spent or, if the budget is not binding, continuing indefinitely.

Let $\dot S=-\beta SI-vS$, $\dot I=\beta SI-\gamma I-qI$ with $\beta,\gamma>0$, $S(0),I(0)>0$, controls $v(t)\in[0,v_{\max}]$ or $q(t)\in[0,q_{\max}]$ measurable, and resource constraints $\int_0^\infty v S\,dt\le X_v$ or $\int_0^\infty q I\,dt\le X_q$ with budgets $X_v,X_q>0$. The objective is to minimize the final size $\int_0^\infty\beta SI\,dt$.

**Theorem (Hansen and Day, 2011).** Under the hypotheses above, optimal controls exist; the optimal vaccination control equals $v_{\max}$ from time $0$ until the budget $X_v$ is exhausted and $0$ afterwards (or $v_{\max}$ for all $t$ if that policy uses less than $X_v$); and if the budget constraint is binding, the optimal isolation control is

$$
q^*(t)=q_{\max}\,\mathbf{1}_{[t_1,t_2]}(t),\qquad \int_{t_1}^{t_2}q_{\max}I(t)\,dt=X_q ,
$$

for some $0\le t_1<t_2<\infty$ characterized by the Pontryagin conditions, while if the policy $q\equiv q_{\max}$ uses at most $X_q$ the optimal isolation control is $q\equiv q_{\max}$. Since at most $S(0)+I(0)$ individuals can ever be isolated, budgets $X_q\ge S(0)+I(0)$ are never binding.

## Depends on

None.

## Proof depends on

- [Final susceptible fraction as a function of the first integral](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-of-first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Controlled SIR model with isoperimetric resource constraints.
2. Pontryagin principle with an extra state for remaining resources and the switching functions.
3. Single-interval isolation structure, front-loaded vaccination and their ordering.

## Sources

- [E. Hansen and T. Day, *Optimal control of epidemics with limited resources*, Journal of Mathematical Biology 62 (2011), 423-451](https://doi.org/10.1007/s00285-010-0341-0)
