# Kussell-Leibler optimal phenotypic switching in fluctuating environments

For a population switching stochastically among phenotypes in a randomly changing environment, the long-term growth rate is maximized when switching rates match the environment's transition rates.

Let the environment be a continuous-time Markov chain on states $k = 1, \dots, n$ with mean durations $\tau_k$ and transition probabilities $T_{lk}$ from $k$ to $l$, and let a population have $n$ phenotypes, phenotype $k$ growing at rate $f_k(\varepsilon)$ in environment $\varepsilon$ and best adapted to environment $k$, with switching rates $H_{lk}$ from phenotype $k$ to $l$. The long-term growth rate $\Lambda(H)$ is the almost-sure Lyapunov exponent $\lim_{t\to\infty} t^{-1}\ln N(t)$ of the total population.

**Theorem (Kussell and Leibler, 2005).** In the regime where environmental durations are long compared with the inverse fitness differences, $\tau_k(f_k(k) - f_l(k)) \gg 1$, the optimal switching rates satisfy

$$
H_{lk}^{\mathrm{opt}} \approx \frac{T_{lk}}{\tau_k},
$$

that is, the rate of switching out of the phenotype adapted to environment $k$ into that adapted to $l$ equals the rate at which the environment changes from $k$ to $l$; the resulting growth-rate deficit relative to an ideal instantly-sensing population is approximately the entropy rate of the environment. Responsive sensing beats stochastic switching only when its cost is below this information-theoretic value.

## Depends on

None.

## Proof depends on

- [Furstenberg–Kesten theorem](../../../Biology/population-dynamics/matrix-population-models/furstenberg-kesten.md)
- [Strict concavity of the long-run growth rate](../../../Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/bet-hedging-in-fluctuating-environments/cohen-bet-hedging/growth-rate-strict-concave-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multi-phenotype population growth with stochastic switching in a Markov environment.
2. The long-term growth rate as a Lyapunov exponent and its optimization over switching rates.
3. Comparison of stochastic switching and sensing strategies and the information cost.

## Sources

- [E. Kussell and S. Leibler, *Phenotypic diversity, population growth, and information in fluctuating environments*, Science 309 (2005), 2075-2078](https://doi.org/10.1126/science.1114383)
