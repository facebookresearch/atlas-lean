# Bayesian regret of posterior sampling for reinforcement learning

Posterior sampling for reinforcement learning, which follows the optimal policy of an MDP sampled from the posterior in each episode, has Bayesian regret $O(\tau S \sqrt{A T \log(SAT)})$ in finite episodic MDPs.

**Theorem (posterior sampling for reinforcement learning).** Let $M^*$ be an episodic MDP with $S$ states, $A$ actions, horizon $\tau$ and rewards in $[0, 1]$, drawn from a known prior $f$. Posterior sampling for reinforcement learning (PSRL) at the start of each episode $k$ samples $M_k$ from the posterior of $M^*$ given the history, computes an optimal policy $\mu_k$ for $M_k$, and follows it for the whole episode. Over $T = k \tau$ time steps, its Bayesian regret satisfies

$$
\mathbb{E}\bigl[ \operatorname{Regret}(T, \pi^{\mathrm{PS}}_{\tau}) \bigr] = O\Bigl( \tau S \sqrt{A T \log(S A T)} \Bigr),
$$

where the regret of an episode is $V^{M^*}_{\mu^*}(s_1) - V^{M^*}_{\mu_k}(s_1)$ summed over episodes and the expectation is over the prior, the transitions and the algorithm's sampling.

## Expansion

The key observation is that, conditioned on the history at the start of an episode, $M_k$ and $M^*$ are identically distributed, so the expected value of the optimal policy of $M^*$ equals that of $M_k$; the regret therefore equals the expected difference between the value of $\mu_k$ in the sampled MDP and in the true MDP, which is controlled by the simulation lemma and confidence sets for transition and reward estimates. Pages needed: the posterior-sampling identity, the episodic simulation lemma, $L^1$ concentration of empirical transition probabilities, and the summation of confidence widths over visits.

## Depends on

- [Regret bound for UCRL2](../../online-regret-and-exploration/ucrl2-regret/regret-bound-for-ucrl2.md)

## Proof depends on

- [Regret bound for UCRL2](../../online-regret-and-exploration/ucrl2-regret/regret-bound-for-ucrl2.md)

## Sources

- I. Osband, D. Russo and B. Van Roy, *(More) efficient reinforcement learning via posterior sampling*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013), 2013; numbering of arXiv:1306.0940v5, Theorem 1. <https://arxiv.org/abs/1306.0940v5>
