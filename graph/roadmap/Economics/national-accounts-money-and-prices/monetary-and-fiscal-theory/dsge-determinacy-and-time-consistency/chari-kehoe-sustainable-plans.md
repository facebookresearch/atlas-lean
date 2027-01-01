# Chari-Kehoe sustainable plans

In a dynamic game between a benevolent government and competitive private agents, an outcome is sustainable exactly when it is supported by reverting to the worst sustainable plan after any deviation, and a stationary Ramsey outcome is sustainable when the government is patient enough.

**Setting.** Time $t=0,1,\dots$, discount factor $\beta\in(0,1)$. Each period the government chooses $\pi_t$ in a compact set, then a continuum of private agents chooses actions whose aggregate is $x_t$; per-period welfare $u(x_t,\pi_t)$ is bounded. The economy has no other state, so the same game starts after every history, and the aggregate private response to a policy $\pi$ that deviates from the plan is given, $x=X(\pi)$. A *sustainable plan* is a history-dependent government strategy and private allocation rule such that after every history private choices form a competitive equilibrium and the government strategy is optimal. Let $\underline{V}$ be the infimum of government values over sustainable plans, assumed attained.

**Theorem (Chari and Kehoe 1990).**

1. A competitive-equilibrium outcome path is the outcome of a sustainable plan iff at every date $t$ its continuation value is at least the supremum of $u(X(\pi),\pi)+\beta\underline{V}$ over the policies $\pi\ne\pi_t$, that is, of the values of the one-period deviations followed by the worst sustainable plan. (Compactness of the policy set alone does not ensure that this supremum is attained.)
2. Suppose the Ramsey outcome is stationary with per-period welfare $u^R$, that repeating the one-shot time-consistent outcome is sustainable with per-period welfare $u^N<u^R$, and that one-period deviation gains are bounded by $B\ge0$. Then the Ramsey outcome is sustainable whenever

    $$
    \beta\ge\frac{B}{B+u^R-u^N}.
    $$

## Expansion

- Necessity in part 1: any sustainable continuation is worth at least the worst value, so a profitable deviation against the worst punishment cannot be deterred.
- Sufficiency: specify play along the path and revert to the worst sustainable plan after deviations; check optimality after every history using the one-shot deviation principle with bounded payoffs.
- Part 2: the repeated time-consistent outcome gives a punishment value at most $u^N/(1-\beta)$; the deviation gain $B$ is outweighed by the loss $\beta(u^R-u^N)/(1-\beta)$ under the stated bound.

## Depends on

- [Kydland-Prescott time inconsistency of optimal plans](kydland-prescott-time-inconsistency.md)

## Proof depends on

None.

## Sources

- V. V. Chari and Patrick J. Kehoe, Sustainable plans, Journal of Political Economy 98(4), 783-802, 1990: [doi:10.1086/261706](https://doi.org/10.1086/261706)
