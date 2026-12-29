# Outcomes at successive visits of a state-action pair come from an independent table

Let $M$ be a finite [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) in which taking action $a$ in state $s$ yields a pair $(r,s')$ of a reward in $[0,1]$ and a next state, with joint law $\nu_{s,a}$. A learning algorithm started in a state $s_1$ chooses each action $a_t$ from the history $s_1,a_1,r_1,\dots,r_{t-1},s_t$, possibly with the help of a random variable $U$ that is drawn beforehand. Given $U$, the history and the current pair $(s,a)$, the outcome has the law $\nu_{s,a}$.

Let the table $(R_i^{s,a},X_i^{s,a})$, for $i\ge1$ and all pairs $(s,a)$, consist of independent entries with laws $\nu_{s,a}$, independent of $U$. Run the algorithm on the table: if step $t$ is the $i$-th visit of the pair $(s_t,a_t)$, the reward and the next state are

$$
r_t=R_i^{s_t,a_t},\qquad s_{t+1}=X_i^{s_t,a_t}.
$$

Then the sequence $s_1,a_1,r_1,s_2,a_2,r_2,\dots$ has the same law as the run of the algorithm in $M$. In this run the outcomes observed at the visits of $(s,a)$ before step $t$ are the first $N$ entries of the row $(s,a)$ of the table, where $N$ is the number of these visits.

The number $N$ is random and depends on the entries, so given $N=n$ the first $n$ entries need not be independent with law $\nu_{s,a}$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

None.

## Expansion

A good expansion conditions on the sequence of the first $t$ pairs, on which the entry used at step $t$ is a fixed entry that no earlier step has used.

## Related topics

- [Reward-stack model of a stochastic bandit](../multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md): the case of one state
- [Equality in law of the reward-stack and canonical bandit models](../multi-armed-bandits/equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md)

## Sources

- ATLAS, [Regret against the optimal average reward](regret-against-optimal-average-reward.md), for the model of a learning algorithm in an unknown MDP only. The statement is derived here.
