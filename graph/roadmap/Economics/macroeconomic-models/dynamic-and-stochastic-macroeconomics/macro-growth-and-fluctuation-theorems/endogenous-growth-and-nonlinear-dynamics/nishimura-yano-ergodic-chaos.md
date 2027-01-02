# Nishimura-Yano chaos with patient planners

Optimal chaos is not an artifact of heavy discounting: for every discount factor strictly between zero and one there is a two-sector optimal growth model with fixed-coefficient technologies whose optimal policy is a unimodal map displaying ergodic chaos.

**Setting.** A two-sector economy has one unit of labor each period, a consumption good and a capital good, both produced with Leontief technologies from labor and capital, and capital fully depreciates. The planner maximizes $\sum_{t\ge0}\beta^tc_t$ with linear utility, and the induced reduced-form model has state space an interval $X=[0,\bar x]$. A map $h:X\to X$ exhibits ergodic chaos if it has an invariant probability measure absolutely continuous with respect to Lebesgue measure under which $h$ is ergodic.

**Theorem (Nishimura and Yano 1995).** For every $\beta\in(0,1)$ there are technology coefficients for which the optimal policy $h_\beta$ of the induced reduced-form model is single-valued, continuous and unimodal (increasing then decreasing), maps an interval $[a,b]\subseteq X$ onto itself, and has an invariant probability measure on $[a,b]$ that is absolutely continuous and ergodic. Both branches of $h_\beta$ can be chosen with slopes of absolute value greater than one; it is this expansion, not absolute continuity alone, that gives optimal paths starting in $[a,b]$ a positive Lyapunov exponent almost surely with respect to that measure.

## Depends on

- [Reduced-form dynamic optimization model](../dynamic-programming-and-optimal-growth/reduced-form-dynamic-optimization-model.md)

## Proof depends on

None.

## Expansion

- Reduce the Leontief economy to a reduced form with a piecewise linear return function and compute the feasibility correspondence.
- For given $\beta$, choose coefficients so that both branches of the candidate policy are linear with slopes of absolute value exceeding one, making it an expanding tent-like map.
- Verify optimality through the Bellman equation with a piecewise linear value function and supporting prices.
- Apply the Lasota-Yorke theorem for piecewise expanding maps to obtain the absolutely continuous ergodic invariant measure.

## Sources

- [Nishimura and Yano, Nonlinear dynamics and chaos in optimal growth: an example, Econometrica 63 (1995)](https://doi.org/10.2307/2171805)
