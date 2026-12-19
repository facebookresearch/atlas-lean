# Adaptive dynamics of payoff-linear strategies

**Setting.** In the iterated prisoner's dilemma, an [$(l, s)$-strategy](is-payoff-linear.md) is a memory-one strategy that enforces $\pi_{\text{co-player}} - l = s\,(\pi_{\text{own}} - l)$ against every co-player, with baseline payoff $l$ and slope $s \in [-1, 1]$. For traits $(l', s')$ and $(l, s)$ with $s' s \ne 1$ write

$$A(l', s'; l, s) = \frac{(1 - s')\, s\, l' + (1 - s)\, l}{1 - s' s}$$

for the payoff of an $(l', s')$-strategy against an $(l, s)$-strategy. The gradients below are taken at a resident trait $(l, s)$ with $-1 < s < 1$, comparing mutant traits $(l', s')$ with the resident's; each selection gradient is the pair of partial derivatives in $l'$ and $s'$ at $(l', s') = (l, s)$.

**Theorem.** Let $-1 < s < 1$.

1. *Infinite population.* The selection gradient of the invasion fitness $A(l', s'; l, s) - A(l, s; l, s)$ is $\big(s/(1 + s),\, 0\big)$: the partial derivatives exist, $\dot l = s/(1 + s)$ and $\dot s = 0$.
2. *Population of $N \ge 2$.* For the effective payoff $A(l', s'; l, s) - \big(A(l', s'; l, s) + A(l, s; l', s')\big)/N$, the selection gradient is $\Big(\dfrac{(N-1)s - 1}{(1 + s) N},\, 0\Big)$, again with existing partial derivatives.
3. *Moran process, $N \ge 2$.* With fitness $1 + w$ times the average payoff and the four payoffs between mutants and residents given by $A$, the [fixation](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics/fixation.md) probability of a single mutant is differentiable in $w$ at $0$, and the selection gradient of this derivative is $\Big(\dfrac{(N-1)s - 1}{2N(1 + s)},\, 0\Big)$, half the gradient of item 2.

## Sources

- C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance", PLoS ONE 8 (2013), e77886, Results ("Adaptive dynamics in infinite populations", "Adaptive dynamics in finite populations", Eqs. (8)–(11) for the statement above) and Methods. The source gives the direction of item 3, citing Imhof and Nowak, as the gradient of the effective payoff; its derivation from the Moran fixation probability and the factor $1/2$ are derived here, <https://doi.org/10.1371/journal.pone.0077886>, PMCID PMC3815207.
