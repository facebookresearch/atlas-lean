# Discounted utility tails of the household decay uniformly

Take the [household with i.i.d. earnings](iid-earnings-euler-inequality.md), including strict feasibility at the borrowing floor and both marginal utility limits, and suppose $\beta R\ge1$, so that $R>1$. Write $z(s)=(R-1)\underline a+w y(s)$, $d=\min_S z>0$ and $\bar z=\max_S z$. For a feasible plan let $x_t=R(a_t-\underline a)+z(s_t)$ be the cash available after reserving the borrowing floor. So

$$
x_t-c_t=a_{t+1}-\underline a\ge0,\qquad x_{t+1}=R(x_t-c_t)+z(s_{t+1}),\qquad x_t\ge d .
$$

1. For every feasible plan, every $T\ge0$ and every income history,

    $$
    \sum_{t=0}^{T}R^{-t}c_t\le x_0+\frac{\bar z}{R-1}\qquad\text{and}\qquad R^{-T}x_T\le x_0+\frac{\bar z}{R-1}.
    $$

2. Suppose $\beta R=1$, or suppose $\beta R>1$ and $\sum_{t\ge0}\beta^t\max\{u(KR^t),0\}<\infty$ for every $K>0$. Then for every $X\ge d$ there are finite numbers $\tau_T(X)$, $T\ge0$, with $\lim_{T\to\infty}\tau_T(X)=0$ such that, for every feasible plan with $x_0\le X$ and on every income history,

    $$
    \sum_{t\ge T}\beta^t\max\{u(c_t),0\}\le\tau_T(X).
    $$

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)

## Proof depends on

- [Geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md), for $-u$, in the case $\beta R=1$

## Expansion

Compare the bounds with the treatment of the income-fluctuation problem in the cited article.

## Sources

- Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”*, Journal of Economic Theory 16(2), 1977, §3, pp. 151–166, <https://doi.org/10.1016/0022-0531(77)90003-5> (not read; unverified): background, for the income-fluctuation model.
- The statement in this form and its proof are derived here.
