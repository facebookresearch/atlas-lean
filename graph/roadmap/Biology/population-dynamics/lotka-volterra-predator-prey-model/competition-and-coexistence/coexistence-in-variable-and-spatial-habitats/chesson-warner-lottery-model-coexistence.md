# Chesson-Warner lottery model: coexistence through environmental fluctuations

In the lottery model of competition for space, overlapping generations and imperfectly correlated recruitment fluctuations give both species positive growth when rare, so species with equal mean fitness coexist.

Let two species occupy a fully saturated habitat with proportions $p_1(t) + p_2(t) = 1$. Each generation a fraction $\delta \in (0, 1]$ of adults dies independently of species, and vacated space is filled in proportion to the per-capita fecundities $\beta_i(t) > 0$, where $(\beta_1(t), \beta_2(t))$ is stationary ergodic with $\mathbb{E}|\ln(\beta_1(t)/\beta_2(t))| < \infty$.

**Theorem (Chesson and Warner, 1981).** With $p_i(t+1) = (1 - \delta)p_i(t) + \delta\,\beta_i(t)p_i(t)/\sum_j\beta_j(t)p_j(t)$, the long-run growth rate of species $i$ when rare is

$$
r_i = \mathbb{E}\,\ln\Bigl(1 - \delta + \delta\,\frac{\beta_i(t)}{\beta_j(t)}\Bigr), \qquad j \ne i,
$$

and the species coexist (each is stochastically bounded away from extinction) when $r_1 > 0$ and $r_2 > 0$. If $\delta < 1$, $\beta_1/\beta_2$ is not almost surely constant and $\mathbb{E}\ln\beta_1 = \mathbb{E}\ln\beta_2$, then both $r_i > 0$ by strict concavity of the logarithm. If $\delta = 1$ (no overlapping generations), $r_1 = -r_2$, so the two invasion rates cannot both be positive: there is no mutual invasibility, and when $r_1 = r_2 = 0$ (for example $\beta_1 = \beta_2$) any coexistence is neutral, with compositions merely drifting or constant.

## Depends on

None.

## Proof depends on

- [Birkhoff's pointwise ergodic theorem](../../../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Strict concavity of the long-run growth rate](../../../../../Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/growth-rate-strict-concave-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The lottery model with random recruitment and adult survival across generations.
2. Low-density growth rates, their integrability and their dependence on fecundity ratios and adult survival.
3. Mutual invasibility implying coexistence; the nonoverlapping case delta = 1.

## Sources

- [P. L. Chesson and R. R. Warner, *Environmental variability promotes coexistence in lottery competitive systems*, Amer. Nat. 117 (1981), 923-943](https://doi.org/10.1086/283778)
