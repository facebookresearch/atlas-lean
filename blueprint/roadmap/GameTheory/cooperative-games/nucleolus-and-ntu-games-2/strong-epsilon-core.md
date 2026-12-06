# Strong ε-core

Let $v$ be a transferable-utility game on a finite player set $N$ with $v(\emptyset) = 0$. For $x \in \mathbb{R}^N$ write $x(S) = \sum_{i \in S} x_i$, and let $e(S, x) = v(S) - x(S)$ be the excess of the coalition $S$ at $x$. For a real number $\varepsilon$, the *strong $\varepsilon$-core* of $v$ is

$$
C_\varepsilon(v) = \{\, x \in \mathbb{R}^N : x(N) = v(N) \text{ and } e(S, x) \le \varepsilon \text{ for every } S \subseteq N \text{ with } S \ne \emptyset \text{ and } S \ne N \,\}.
$$

Three conventions fix the meaning. The vectors are efficient, $x(N) = v(N)$, with no separate individual-rationality requirement. The slack $\varepsilon$ is one additive amount, the same for every proper nonempty coalition and not multiplied by the coalition's size; the *weak* $\varepsilon$-core, which allows the slack $|S|\,\varepsilon$ to the coalition $S$, is a different set. And $\varepsilon$ ranges over all reals, negative values included.

## Expansion

Statement prerequisites:

- [Cooperative game with transferable utility](../shapley-value/coop-game.md)
- [Proper nonempty coalitions](mem-proper-coalitions.md)

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
- [Bejan and Gómez, *Core extensions for non-balanced TU-games*](https://doi.org/10.1007/s00182-008-0135-4), §2: strong versus weak relaxation (there for nonnegative worths).
