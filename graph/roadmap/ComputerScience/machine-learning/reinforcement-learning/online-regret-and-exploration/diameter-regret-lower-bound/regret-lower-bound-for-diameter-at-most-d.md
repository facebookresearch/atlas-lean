# Regret lower bound for MDPs of diameter at most $D$

Let $\mathfrak A$ be any learning algorithm for the [average-reward regret](../regret-against-optimal-average-reward.md) setting, and let $S, A \ge 10$, $D \ge 12$ with $D \ge 20 \log_A S$, and $T \ge DSA$ be natural numbers. Write $D' = D/4$, $k = \lfloor S/2 \rfloor$ and $A' = \lfloor (A - 1)/2 \rfloor$. Then there are an MDP $M$, depending on $\mathfrak A$, $S$, $A$, $D$ and $T$, with at most $S$ states, at most $A$ actions and [diameter](../diameter-of-an-mdp.md) at most $D$, and a state $s$ of $M$, such that

$$
\mathbb E\big[\Delta(M, \mathfrak A, s, T)\big] > 0.015 \sqrt{D' k A' T}.
$$

## Remarks

The source's claims beyond the statement above. Theorem 5 states: "For any algorithm $\mathfrak A$, any natural numbers $S, A \ge 10$, $D \ge 20 \log_A S$, and $T \ge DSA$, there is an MDP $M$ with $S$ states, $A$ actions, and diameter $D$, such that for any initial state $s \in \mathcal S$ the expected regret of $\mathfrak A$ after $T$ steps is $\mathbb E[\Delta(M, \mathfrak A, s, T)] \ge 0.015 \cdot \sqrt{DSAT}$" (Section 2, p. 1567). Its footnote 5 reads: "As already mentioned, the diameter of any MDP with $S$ states and $A$ actions is at least $\log_A S - 3$." (p. 1567). Footnote 11 reads: "Otherwise we have $D < 12$, so that due to the made assumptions $A > 2S$. In this case we employ a different construction: … This yields $\Omega(\sqrt{SAT})$ regret, which is sufficient, since $D$ is bounded in this case." (Section 6, p. 1582).

## Depends on

- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)
- [Diameter of a Markov decision process](../diameter-of-an-mdp.md)

## Proof depends on

- [Size, diameter and optimal average reward of the lower-bound MDPs](size-and-diameter-of-the-lower-bound-mdps.md)
- [Merging the start states makes the lower-bound MDP easier to learn](merging-the-start-states-of-the-lower-bound-mdp.md)
- [Regret lower bound in the merged two-state MDP](regret-lower-bound-merged-two-state-mdp.md)

## Related topics

- [Regret bound for UCRL2](../ucrl2-regret-bound.md)
- [Minimax regret lower bound for episodic MDPs with stage-dependent transitions](../episodic-minimax-regret-lower-bound.md)
- [Minimax regret lower bound for Gaussian bandits](../../multi-armed-bandits/minimax-regret-lower-bound-for-gaussian-bandits.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, pp. 1582–1586, the proof of Theorem 5 for $\delta = 4/D \le \frac13$: the composite MDP with $\le S$ states, $\le A$ actions and diameter $\le D$ (p. 1583), the merged MDP (p. 1583), and the bound $\mathbb E^*[\Delta(M, \mathfrak A, s_\circ, T)] \ge \mathbb E^*[\Delta(M', \mathfrak A, s_\circ^*, T)] > 0.015\sqrt{D'kA'T}$ (pp. 1583 and 1586), with $\mathbb E^*$ the expectation over a uniformly random choice of the good copy and good action.
