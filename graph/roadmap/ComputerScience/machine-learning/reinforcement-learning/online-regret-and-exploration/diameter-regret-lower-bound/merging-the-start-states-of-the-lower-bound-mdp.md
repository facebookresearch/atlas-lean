# Merging the start states makes the lower-bound MDP easier to learn

Let $M$ be the [composite MDP](lower-bound-mdps-for-a-given-diameter.md) with good copy $s_\circ^*$ and good action $a^*$, and let $M'$ be the merged two-state MDP, with good action $(s_\circ^*, a^*)$. Then $M$ and $M'$ have the [same optimal average reward](size-and-diameter-of-the-lower-bound-mdps.md), and learning $M'$ is easier: for every learning algorithm $\mathfrak A$ for $M$, started in one of the states $s_\circ$ of $M$, there is a learning algorithm for $M'$, started in $s_\circ$, whose expected [regret](../regret-against-optimal-average-reward.md) after $T$ steps is at most the expected regret $\mathbb E[\Delta(M, \mathfrak A, s_\circ, T)]$ of $\mathfrak A$ after $T$ steps, for every $T$.

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

- [Size, diameter and optimal average reward of the lower-bound MDPs](size-and-diameter-of-the-lower-bound-mdps.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, p. 1583: "Actually, in the analysis we will consider the simpler MDP where all $s_\circ$-states are identified. We set this state to be the initial state. This MDP is equivalent to a single MDP $M'$ like the one in Figure 3 with $kA'$ actions … Note that learning this MDP is easier (as the learner is allowed to switch between different $s_\circ$-states without any cost for transition), while its optimal average reward is the same", used there as $\mathbb E^*[\Delta(M, \mathfrak A, s_\circ, T)] \ge \mathbb E^*[\Delta(M', \mathfrak A, s_\circ^*, T)]$, with $\mathbb E^*$ the expectation over a uniformly random choice of $(s_\circ^*, a^*)$.
