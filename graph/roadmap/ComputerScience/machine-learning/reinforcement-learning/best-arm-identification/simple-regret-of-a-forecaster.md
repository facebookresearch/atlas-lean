# Simple regret of a forecaster

Let $K \ge 2$ arms be given, arm $i$ with a fixed probability distribution $\nu_i$ over $[0, 1]$ with expectation $\mu_i$;
at the rounds when arm $i$ is pulled, its reward is drawn at random according to $\nu_i$, independently of all previous
rewards. A forecaster is a pair of an allocation strategy and a recommendation strategy: at each round $t = 1, 2, \dots$,
it chooses an arm $I_t$ to pull, based on the rewards of the rounds before $t$, gets to see the reward of $I_t$, and outputs
a recommendation $J_t \in \{1, \dots, K\}$, based on the rewards of the rounds up to $t$; both choices may also use an
external randomization. Let $\mu^* = \max_{i = 1, \dots, K} \mu_i$ and $\Delta_i = \mu^* - \mu_i$. The simple regret at
round $n$ is

$$
r_n = \mu^* - \mu_{J_n} = \Delta_{J_n},
$$

and the cumulative regret at round $n$ is $R_n = \sum_{t=1}^n (\mu^* - \mu_{I_t})$.

## Depends on

- [Stochastic k-armed bandit](../multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../multi-armed-bandits/canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../multi-armed-bandits/canonical-bandit-model/max-mean.md)
- [History of a bandit interaction](../multi-armed-bandits/canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../multi-armed-bandits/canonical-bandit-model/policy.md)
- [Stochastic k-armed bandits: canonical history law](../multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)

## Proof depends on

None. This page is a definition.

## Sources

- S. Bubeck, R. Munos and G. Stoltz, "Pure exploration in finitely-armed and continuous-armed bandits", *Theoretical Computer Science* 412(19) (2011), 1832–1852; the version read is arXiv:0802.2655v6, whose numbering and pages are used here, <https://arxiv.org/abs/0802.2655v6>: Section 2, the arms, the forecaster of Figure 1, the simple regret and the cumulative regret (pp. 4–5).
