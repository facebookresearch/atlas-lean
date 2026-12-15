# Measurability of the rewards read off a history

Let $k$ and $t$ be natural numbers, let
$i$ be an arm and let $m \ge 0$. The map that sends a history $h$ of $t$ rounds of a $k$-armed
bandit to $r_m(i, h)$, the reward of the $(m + 1)$-th round of $h$ in which arm $i$ is played,
and $0$ if there is none (`nthReward`), is measurable. Histories carry the product
$\sigma$-algebra of the discrete $\sigma$-algebra on the arms and the Borel $\sigma$-algebra on
the rewards.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362. The source models rewards by sequences indexed separately for each arm; it does not state measurability of this finite-history readout. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
