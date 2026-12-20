# Synchronous speedy Q-learning

Speedy Q-learning updates every state-action pair at each step from one fresh next-state sample of a generative model. It applies the empirical Bellman optimality operator to the current and to the previous iterate, and corrects with the step size $\alpha_k = 1/(k+1)$ for the first difference and the step size $1 - \alpha_k = k/(k+1)$ for the second.

Let $M$ be a discounted Markov decision process with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, the set $Z = X \times A$ of its $n = \lvert Z \rvert$ state-action pairs, transition probabilities $P(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$ (a [stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)), rewards $r(x, a)$ with $\lvert r(x, a) \rvert \le R_{\max}$, and a discount factor $\gamma \in (0, 1)$. An action-value function is a map $Q : Z \to \mathbb{R}$. Given an initial action-value function $Q_0$ and a number of iterations $T \ge 1$, synchronous speedy Q-learning sets $Q_{-1} = Q_0$ and, for $k = 0, 1, \dots, T - 1$, with $\alpha_k = 1/(k+1)$, does the following. For each pair $(x, a) \in Z$ it draws a next state $y_k \sim P(\cdot \mid x, a)$ from a [generative model](../../bandits-and-exploration/sample-complexity-and-exploration/pac-and-generative-planning/planning-with-a-generative-model/generative-model-of-an-mdp.md), applies the empirical Bellman optimality operator

$$
\mathcal{T}_k Q(x, a) = r(x, a) + \gamma \max_{b \in A} Q(y_k, b)
$$

to $Q = Q_{k-1}$ and $Q = Q_k$, and sets

$$
Q_{k+1}(x, a) = Q_k(x, a) + \alpha_k\bigl(\mathcal{T}_k Q_{k-1}(x, a) - Q_k(x, a)\bigr) + (1 - \alpha_k)\bigl(\mathcal{T}_k Q_k(x, a) - \mathcal{T}_k Q_{k-1}(x, a)\bigr).
$$

It returns $Q_T$. The next states drawn at the different pairs and iterations are independent, the one drawn at $(x, a)$ having law $P(\cdot \mid x, a)$.

## Depends on

- [Generative model of an MDP](../../bandits-and-exploration/sample-complexity-and-exploration/pac-and-generative-planning/planning-with-a-generative-model/generative-model-of-an-mdp.md)
- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, Advances in Neural Information Processing Systems 24 (NIPS 2011), <https://papers.nips.cc/paper_files/paper/2011/hash/ab1a4d0dd4d48a2ba1077c4494791306-Abstract.html>: Section 2 (the setting and Assumption 1, p. 2) and Section 3.1, Algorithm 1 and equation (1) (p. 3).
