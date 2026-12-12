# Every Markov decision process is a fixed-sum stochastic game with one adversary action

Let $M$ be a Markov decision process with finitely many states and actions, nonnegative transition
probabilities summing to $1$ from each state under each action, and payoffs in $[0, R]$. Let $G$
be the fixed-sum stochastic game `ofMDP` whose adversary has a single action: the agent
receives the payoff of $M$, the adversary receives $R$ minus it, and the transitions are those of
$M$. Then the Markov decision process of the agent in $G$ (`agentMDP`) is $M$, and every
history-dependent policy $\sigma$ of $M$ with every action available is the policy `mdpPolicy`
induced by some agent policy $\pi$ of $G$; for every start state $s$ and horizon $T \ge 1$, every
adversary policy gives $\pi$ its guaranteed value $U(s, \pi, T)$, and $U(s, \pi, T)$ is the
average over the first $T$ steps of the expected payoffs of $\sigma$ in $M$ from $s$
(`HistoryPolicy.expectedReward`).

## Sources

- Brafman and Tennenholtz (2002), Section 2.1, p. 216: an MDP is a stochastic game in which the adversary has a single action at each state.
