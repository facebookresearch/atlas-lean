# General-sum stochastic game

A general-sum two-player stochastic game is played like a fixed-sum one, but its two payoffs need not have a constant sum. Only the first player's payoffs enter the values below.

**Definition.** A general-sum two-player stochastic game $M$ consists of a nonempty finite state set $S$, nonempty finite action sets $A$ for the first player (the agent) and $B$ for the second player (the adversary), reward functions $r, r' : S \times A \times B \to \mathbb{R}$ giving the payoffs of the agent and of the adversary, and transition probabilities $P_M(s, t, a, b) \ge 0$ with $\sum_{t \in S} P_M(s, t, a, b) = 1$ for all $s \in S$, $a \in A$ and $b \in B$. Histories and policies are as for fixed-sum games, with the reward pair $(r, r')$ recorded at each step.

**Values.** For $T \ge 1$, a start state $s$, an agent policy $\pi$ and an adversary policy $\rho$, $U_M(s, \pi, \rho, T)$ is the expected value of $\frac1T\sum_{i=1}^{T} r(s_i, a_i, b_i)$, where $s_1 = s$, at each stage $i$ the actions $a_i$ and $b_i$ are drawn independently from $\pi$ and $\rho$ applied to the history so far, and $s_{i+1}$ is drawn from $P_M(s_i, \cdot, a_i, b_i)$. The agent's guaranteed $T$-step value is $U_M(s, \pi, T) = \inf_\rho U_M(s, \pi, \rho, T)$, the infimum over adversary policies.

A game as on [Fixed-sum stochastic game](fixed-sum-stochastic-game.md) is the special case in which $r + r'$ is constant at each state and both payoffs lie in $[0, R_{\max}]$; its values $U_M(s, \pi, \rho, T)$ are the ones defined here.

## Depends on

- [History of a fixed-sum stochastic game](../history.md)
- [Policy in a fixed-sum stochastic game](../policy.md)

## Proof depends on

None.

## Sources

- M. Kearns, Y. Mansour and S. Singh, [*Fast Planning in Stochastic Games*](https://www.cis.upenn.edu/~mkearns/papers/sparsegame.pdf), UAI 2000, author's PDF, §2, p. 2 (general-sum stochastic games).
- R. I. Brafman and M. Tennenholtz, [*R-max – A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*](https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf), *Journal of Machine Learning Research* 3 (2002), §2.1, pp. 216–217 (histories, policies and $U_M$).
