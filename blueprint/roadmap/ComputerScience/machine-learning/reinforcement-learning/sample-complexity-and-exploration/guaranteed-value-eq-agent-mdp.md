# A fixed-sum stochastic game whose adversary has one action is a Markov decision process

Let $G$ be a fixed-sum stochastic game with finitely many states and agent actions whose adversary
has exactly one action $b_0$. Let $M$ be the Markov decision process of the agent's payoffs and
transitions under $b_0$, with payoff $r(s, (a, b_0))$ and transition probabilities
$P(s, (a, b_0), s')$ for the action $a$ in the state $s$ (`agentMDP`, stochastic by
`agentMDP_stochastic`). For an agent policy $\pi$, let $\tilde\pi$ be the history-dependent policy
of $M$ that plays, after a history of states and agent actions, what $\pi$ plays at that history
with the action $b_0$ and the payoffs recorded at every step (`mdpPolicy`). Then for every start
state $s$ and horizon $T \ge 1$, every adversary policy $\rho$ gives $\pi$ its guaranteed value,
$U(s, \pi, \rho, T) = U(s, \pi, T)$, and

$$U(s, \pi, T) = \frac{1}{T} \sum_{t < T} \mathbb{E}_s^{\tilde\pi}\left[r(s_t, (a_t, b_0))\right],$$

the average over the first $T$ steps of the expected payoffs of $\tilde\pi$ in $M$ from $s$
(`HistoryPolicy.expectedReward`).

## Sources

- Brafman and Tennenholtz (2002), Section 2.1, p. 216: an MDP is a stochastic game in which the adversary has a single action at each state.
