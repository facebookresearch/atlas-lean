# Bounded total reward in an episodic MDP

Consider a stationary episodic MDP with nonempty finite state and action sets, a positive integer horizon $H$, an initial distribution, and a reward $r_h$ at each decision stage $h=0,\ldots,H-1$. At stage $h$, a history-dependent randomized policy may choose an action distribution using the stage $h$ and the observed history $(s_0,a_0,r_0,\ldots,s_{h-1},a_{h-1},r_{h-1},s_h)$, which consists of the previous states, actions, and rewards together with the current state (only $s_0$ at stage zero). The MDP has bounded total reward with budget one if, under the trajectory law from its initial distribution for every such policy, the following conditions hold jointly almost surely:

$$
0\le r_h\le 1\quad(0\le h<H),\qquad \sum_{h=0}^{H-1}r_h\le 1.
$$

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](../online-regret-and-exploration/is-stationary.md)
- [History-dependent randomized policies and trajectory laws](../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Sources

- Y. Li, R. Wang, and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", FOCS 2021, doi:10.1109/FOCS52979.2021.00097; arXiv:2111.00633v1, Assumption 2.1, p. 6.
