# A prior on episodic Markov decision processes

Fix known finite nonempty sets of states $\mathcal S$ and actions $\mathcal A$ of sizes $S$ and $A$, and a known integer episode length $\tau \ge 1$. A prior $f$ is a probability law on Markov decision processes (MDPs) with these data. The true MDP $M^*$ is drawn once from $f$ and is used in every episode.

Write $\rho$ for the initial state distribution of each episode. In an MDP $M$, taking action $a$ in state $s$ gives a reward with law $R^M_a(s)$ on $[0,1]$ and a transition with law $P^M_a(\cdot\mid s)$ on $\mathcal S$. These laws do not depend on the stage.

A deterministic Markov policy $\mu$ takes action $\mu(s,i)\in\mathcal A$ in state $s$ at stage $i\in\{1,\ldots,\tau\}$. Its value $V^M_{\mu,i}(s)$ is the expected sum from stage $i$ through $\tau$ of the **mean** rewards, starting in $s$ and following $\mu$ with transitions $P^M$. Thus the stationary episodic MDP used for values has the means of $R^M_a(s)$ as its reward function; the observed rewards themselves can be random. Stage $i$ corresponds to index $i-1$ in the zero-based value convention.

For each $M$, fix a policy $\mu^M$ attaining the optimal value at every state and stage.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](../../online-regret-and-exploration/is-stationary.md)
- [Value of a Markov policy in a tabular episodic MDP](../../online-regret-and-exploration/value.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md)
- [Optimal Markov policies exist in a tabular episodic MDP](../../online-regret-and-exploration/exists-value-eq-optimal-value.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- I. Osband, D. Russo and B. Van Roy, [*(More) Efficient Reinforcement Learning via Posterior Sampling*](https://proceedings.neurips.cc/paper_files/paper/2013/file/6a5889bb0190d0211a991f47bb19a777-Paper.pdf), *Advances in Neural Information Processing Systems* 26 (2013), §1, p. 2 and footnote 1 (prior), §2, pp. 2–3 (MDP, policy and value), and §3.1, Theorem 1, p. 4 (law of the true MDP).
