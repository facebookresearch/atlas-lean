# Merging the start states makes the lower-bound MDP easier to learn

Let $M$ be the [composite MDP and $M'$ the merged two-state MDP](lower-bound-mdps-for-a-given-diameter.md), built from the same copies and parameters, and for a good copy $s_\circ^*$ and a good action $a^*$ write $M_{(s_\circ^*, a^*)}$ and $M'_{(s_\circ^*, a^*)}$ for them with that choice, the good action of $M'$ being the pair $(s_\circ^*, a^*)$. For each choice, $M_{(s_\circ^*, a^*)}$ and $M'_{(s_\circ^*, a^*)}$ have the [same optimal average reward](size-and-diameter-of-the-lower-bound-mdps.md). Learning $M'$ is easier: for every learning algorithm $\mathfrak A$ for $M$ started in one of the states $s_\circ$ of $M$, there is a learning algorithm $\mathfrak A'$ for $M'$, namely $\mathfrak A$ acting on $M'$, where switching between the states $s_\circ$ costs nothing, fixed by $\mathfrak A$ and that start state and the same for every choice of the good copy and good action, such that for every $T$

$$
\mathbb E^*\big[\Delta(M_{(s_\circ^*, a^*)}, \mathfrak A, s_\circ, T)\big] \ge \mathbb E^*\big[\Delta(M'_{(s_\circ^*, a^*)}, \mathfrak A', s_\circ, T)\big],
$$

where $\mathbb E^*$ is the expectation over a uniformly random choice of $(s_\circ^*, a^*) \in \{1, \dots, k\} \times \{1, \dots, A'\}$ and $\Delta$ is the [regret](../regret-against-optimal-average-reward.md) after $T$ steps.

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

- [Size, diameter and optimal average reward of the lower-bound MDPs](size-and-diameter-of-the-lower-bound-mdps.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, p. 1583: "Actually, in the analysis we will consider the simpler MDP where all $s_\circ$-states are identified. We set this state to be the initial state. This MDP is equivalent to a single MDP $M'$ like the one in Figure 3 with $kA'$ actions … Note that learning this MDP is easier (as the learner is allowed to switch between different $s_\circ$-states without any cost for transition), while its optimal average reward is the same", used there as $\mathbb E^*[\Delta(M, \mathfrak A, s_\circ, T)] \ge \mathbb E^*[\Delta(M', \mathfrak A, s_\circ^*, T)]$, with $\mathbb E^*$ the expectation over a uniformly random choice of $(s_\circ^*, a^*)$.
