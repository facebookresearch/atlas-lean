# Least core

Let $v$ be a transferable-utility game on a finite player set $N$ with $n \ge 2$ players, and let $\mathcal{P}$ be the family of coalitions $S \subseteq N$ with $S \ne \emptyset$ and $S \ne N$, which is nonempty because $n \ge 2$. For $x \in \mathbb{R}^N$ let

$$
\mu_v(x) = \max_{S \in \mathcal{P}} \bigl(v(S) - x(S)\bigr)
$$

be the largest excess of a proper nonempty coalition at $x$, where $x(S) = \sum_{i \in S} x_i$. The *least core* of $v$ is the set of efficient vectors whose largest proper-coalition excess is as small as possible:

$$
LC(v) = \{\, x \in \mathbb{R}^N : x(N) = v(N) \text{ and } \mu_v(x) \le \mu_v(y) \text{ for every } y \in \mathbb{R}^N \text{ with } y(N) = v(N) \,\}.
$$

The minimization runs over all efficient vectors, not only over imputations, and neither the empty coalition nor $N$ enters $\mu_v$.

## Expansion

Statement prerequisites:

- [Cooperative game with transferable utility](../shapley-value/coop-game.md)
- [Proper nonempty coalitions](mem-proper-coalitions.md)

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
