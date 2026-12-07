# Optimal policy with flexible prices

In the [linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md), consider its flexible-price limit, in which $q_\pi = 0$ and the aggregate-supply
relation becomes $y_t + \psi(\hat\tau_t - \hat\tau^*_t) = 0$: choose bounded processes $\{\pi_t, y_t, \hat\tau_t, \hat b_t\}_{t\ge t_0}$ to minimize $\tfrac12 q_y\mathbb{E}_{t_0}\sum_{t\ge t_0}\beta^{t-t_0}y_t^2$, with $q_y > 0$, subject to that relation and the
solvency condition, given $\hat b_{t_0-1}$ and bounded exogenous processes, with public debt nominal and riskless. For bounded paths the flow solvency condition is
equivalent to its forward-integrated form,

$$\hat b_{t-1} - \pi_t - \sigma^{-1}y_t + f_t = (1 - \beta)\,\mathbb{E}_t\sum_{T\ge t}\beta^{T-t}\bigl[b_yy_T + b_\tau(\hat\tau_T - \hat\tau^*_T)\bigr],$$

the source's (25) with its footnote 20.

1. A plan is optimal if and only if $y_t = 0$ and $\hat\tau_t = \hat\tau^*_t$ for every $t \ge t_0$, and such plans exist.
2. Every optimal plan has $\pi_t = \hat b_{t-1} + f_t$ for every $t \ge t_0$, so that $\pi_t - \mathbb{E}_{t-1}\pi_t = f_t - \mathbb{E}_{t-1}f_t$ for every $t > t_0$.
3. Among optimal plans, those with $\mathbb{E}_t\pi_{t+1} = 0$ for every $t \ge t_0$ are exactly those with $\hat b_t = -\mathbb{E}_tf_{t+1}$ for every $t \ge t_0$.

*Proof.*

- *Part 1.* The objective is nonnegative and is $0$ exactly when $y_t = 0$ almost surely for every $t$, and then the aggregate-supply relation gives $\hat\tau_t = \hat\tau^*_t$. Such a plan is
    feasible: with $y_t = 0$ and $\hat\tau_t = \hat\tau^*_t$ the forward-integrated condition reads $\hat b_{t-1} - \pi_t = -f_t$, which holds for any bounded debt path once $\pi_t = \hat b_{t-1} + f_t$.
- *Part 2.* The identity just used is forced at every $t$ along an optimal plan; since $\hat b_{t-1}$ is known at date $t - 1$, taking $\mathbb{E}_{t-1}$ and subtracting gives the second formula.
- *Part 3.* By part 2, $\mathbb{E}_t\pi_{t+1} = \hat b_t + \mathbb{E}_tf_{t+1}$. $\square$

Expected inflation, and with it the path of nominal debt, is otherwise left undetermined; the source selects $\mathbb{E}_t\pi_{t+1} = 0$ by a small preference for inflation stabilization, and notes
that small monetary frictions would instead select $\mathbb{E}_t\pi_{t+1} = -r^*_t$, so that $\hat b_t = -r^*_t - \mathbb{E}_tf_{t+1}$. The
source's further analysis of this section, with riskless indexed debt, is on [optimal policy with indexed debt and flexible prices](optimal-policy-with-indexed-debt-and-flexible-prices.md).

## Depends on

- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 3, equations (28)–(29) and the results after them, with footnote 21 (pp.288–289).
