# Kehoe-Levine debt-constrained equilibrium

In economies where agents may default to autarky, a debt-constrained equilibrium at summable positive prices is efficient relative to the allocations that satisfy every agent's participation constraint at every history.

**Setting.** Take the [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md) with finitely many agents and states. A debt-constrained equilibrium consists of date-zero prices $p(s^t)>0$ for history-contingent goods and an allocation such that each agent maximizes utility over plans satisfying the date-zero budget and the participation constraints at every history, and markets clear. Prices are summable: $\sum_t\sum_{s^t}p(s^t)Y(s_t)<\infty$.

**Theorem (Kehoe and Levine 1993).**

In the one-good specialization in which the post-default spot-market option reduces to consuming the protected endowment, any debt-constrained equilibrium at summable positive prices is constrained efficient. This conditional welfare conclusion does not assert existence at summable prices or price support for every interior efficient allocation; those claims require separate hypotheses and statements.

## Expansion

- A constrained improvement would violate some agent's budget; summability of the prices allows aggregation of the budget inequalities.
- Existence is a separate question. One can truncate to finite horizons, apply a fixed-point theorem with the participation constraints as convex restrictions on each agent's choice set, and pass to the limit using bounded endowments. Which additional hypotheses make this work and give summable prices?
- Price support is another one. One can separate the constrained-feasible upper contour set of an interior constrained-efficient allocation by a hyperplane. When does this give summable supporting prices?

## Depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Proof depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Sources

- [Kehoe and Levine (1993), Debt-Constrained Asset Markets, Review of Economic Studies 60(4), 865-888](https://doi.org/10.2307/2298103)
