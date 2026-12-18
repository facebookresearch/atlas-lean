# Reward bound for a repeatedly visited state-action pair

Let a stationary episodic MDP have nonempty finite state and action sets $\mathcal S$ and $\mathcal A$, an initial distribution $\mu$ on $\mathcal S$, horizon $H\ge S=|\mathcal S|$, and bounded total reward with budget one. At each stage, conditional on the observed history and the current pair $(s,a)$, the reward has law $R(s,a)$ and the next state has law $P(\cdot\mid s,a)$, with the two draws conditionally independent. Fix $(s,a)\in\mathcal S\times\mathcal A$. If under some history-dependent randomized policy the event of choosing $a$ in state $s$ at two distinct decision stages in $\{0,\ldots,H-1\}$ has positive probability, then a draw from $R(s,a)$ is at most $2S/H$ almost surely.

## Depends on

- [Bounded total reward in an episodic MDP](bounded-total-episodic-reward.md)
- [Episodic Markov decision process with stage-dependent transitions](../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](../online-regret-and-exploration/is-stationary.md)
- [History-dependent randomized policies and trajectory laws](../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Sources

- Y. Li, R. Wang, and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", FOCS 2021, doi:10.1109/FOCS52979.2021.00097; arXiv:2111.00633v1, Lemma 2.1, pp. 6–7.
