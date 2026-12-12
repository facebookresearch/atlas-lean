# Regret lower bound in the merged two-state MDP

Let $k, A' \ge 1$ be integers with $kA' \ge 20$, let $D \ge 12$ be a natural number, $D' = D/4$ and $\delta = 1/D' = 4/D$ (so $\delta \le \frac13$), let $T$ be a natural number with $T \ge 16 D' k A'$, and let $\varepsilon = \frac15 \sqrt{kA'/(T D')}$. For $a \in \{1, \dots, kA'\}$ let $M'_a$ be the [merged two-state MDP](lower-bound-mdps-for-a-given-diameter.md) with $kA'$ actions, parameters $\delta$ and $\varepsilon$ and good action $a$. Then for every learning algorithm $\mathfrak A$, with the good action chosen uniformly at random,

$$
\frac{1}{kA'} \sum_{a=1}^{kA'} \mathbb E\big[\Delta(M'_a, \mathfrak A, s_\circ, T)\big] > 0.015 \sqrt{D' k A' T},
$$

where $\Delta$ is the [regret against the optimal average reward](../regret-against-optimal-average-reward.md); in particular $\mathbb E[\Delta(M'_a, \mathfrak A, s_\circ, T)] > 0.015\sqrt{D'kA'T}$ for some good action $a$.

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

- [Change of measure for visit counts in the two-state MDP](visit-count-change-of-measure-two-state-mdp.md)
- [Size, diameter and optimal average reward of the lower-bound MDPs](size-and-diameter-of-the-lower-bound-mdps.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, pp. 1583–1586, the proof of Theorem 5 for the merged MDP $M'$: the reduction to deterministic algorithms, (34)–(37), the choice $\varepsilon := c\sqrt{kA'/(TD')}$ with $c := \frac15$ (p. 1586), the bound $T \ge DSA \ge 16 D' k A'$ (p. 1585), and the conclusion "since by assumption $S, A \ge 10$ so that $kA' \ge 20$, it follows that $\mathbb E^*[\Delta(M', \mathfrak A, s, T)] > 0.015\sqrt{D'kA'T}$" (p. 1586), with $\mathbb E^*$ the expectation over a uniformly random good action. The assumption $\delta \le \frac13$ is made on p. 1582.
