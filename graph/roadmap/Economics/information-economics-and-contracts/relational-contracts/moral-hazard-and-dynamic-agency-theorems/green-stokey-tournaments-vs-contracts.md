# Green–Stokey tournaments versus independent contracts

Tournaments filter out common shocks: when the common shock is diffuse enough they beat contracts on own output, and as the number of agents grows the best tournament does as well as contracts that observe the common shock.

**Setting.** $N\ge2$ identical agents with utility $u(w)-c(e)$, $u$ strictly increasing and strictly concave, produce $y_i=e_i+\theta+\varepsilon_i$, with $\varepsilon_i$ i.i.d. with a continuous density and the common shock $\theta=\lambda Z$, $\lambda>0$, $Z$ nondegenerate with a density, independent of the $\varepsilon_i$. A risk-neutral principal implements a target effort $e^*$ above the minimum effort for every agent, subject to participation at $\bar U$. Let $K_T$, $K_I$ and $K_\theta$ be the minimal expected wage per agent using a tournament, an independent contract $w(y_i)$, and a contract $w(y_i-\theta)$ with $\theta$ observed.

**Theorem (Green and Stokey 1983).**

1. Fix $N\ge2$ and assume a tournament implements $e^*$ at finite cost and that $K_I(\lambda)\to+\infty$ as $\lambda\to\infty$ under the admissible wage and noise restrictions. Because $K_T$ is independent of the common shock, the tournament is then cheaper for all sufficiently large $\lambda$. For a primitive version, state the Green–Stokey restrictions giving feasibility and the needed cost comparison.
2. As $N\to\infty$, $K_T\to K_\theta$, independently of the distribution of $\theta$.

## Expansion

- Rank orders are invariant to $\theta$, so $K_T$ does not depend on $\lambda$, while $K_I$ grows without bound in the risk premium as $\lambda\to\infty$.
- When all agents exert $e^*$, an agent's normalized rank converges to the quantile of its own $\varepsilon_i$ by the Glivenko–Cantelli theorem.
- Approximate the optimal $\theta$-observed contract by a prize schedule in normalized rank, and pass to the limit in the incentive and participation constraints.

## Depends on

- [Rank-order tournament](rank-order-tournament.md)

## Proof depends on

- [Rank-order tournament](rank-order-tournament.md)

## Sources

- [Green and Stokey (1983), A Comparison of Tournaments and Contracts, Journal of Political Economy 91, 349–364](https://doi.org/10.1086/261153)
