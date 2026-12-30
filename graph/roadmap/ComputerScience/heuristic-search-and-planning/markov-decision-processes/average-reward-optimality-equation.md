# Average-reward optimality equation

Let $M$ be a finite Markov decision process with state set $S$, action set $A$, rewards $r(s,a)$ and
transition probabilities $P(s' \mid s,a)$, and suppose $M$ is strongly connected. Then there exist
$\rho \in \mathbb{R}$ and $v : S \to \mathbb{R}$ such that for every $s \in S$

$$\rho + v(s) = \max_{a \in A}\Big[r(s,a) + \sum_{s'} P(s' \mid s,a)\, v(s')\Big].$$

For any such pair, $\rho = \rho^*$ is the optimal long-run average reward from every starting state,
and every policy that is greedy with respect to $v$ is optimal.

## Expansion

- Statement prerequisite: Define the long-run average reward of a history-dependent policy from a given starting state as the liminf, as $T\to\infty$, of the expected average reward over the first $T$ steps.
- Statement prerequisite: Define the optimal value from each starting state as the supremum of this liminf criterion over policies, and define an average-reward optimal policy as one attaining that value from every starting state.

## Depends on


- [History-dependent randomized policies and trajectory laws](history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Communicating Markov decision process](history-dependent-policies/communicating-mdp.md)
- [Average-reward Bellman optimality equation](../../machine-learning/reinforcement-learning/markov-decision-processes/is-acoe.md)

## Proof depends on


- [Bellman's operator is a contraction](../value-iteration/bellman-contracting.md)
- [Average-reward optimality from a Bellman solution](../../machine-learning/reinforcement-learning/markov-decision-processes/average-reward-verification.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Theorem 38.2. <https://tor-lattimore.com/downloads/book/book.pdf>
