# The least-core value is attained

The largest excess of a proper nonempty coalition attains its minimum over the efficient payoff vectors, so the least core is nonempty.

**Theorem.** Let $v$ be a [transferable-utility game](../shapley-value/coop-game.md) on a finite set $N$ of at least two players, so that $v(\emptyset) = 0$. For an efficient payoff vector $x \in \mathbb{R}^N$, one with $\sum_{i \in N} x_i = v(N)$, let $\mu_v(x)$ be the [largest excess](largest-excess.md) $v(S) - \sum_{i \in S} x_i$ of a proper nonempty coalition $S$. Then:

1. some efficient $x^*$ has $\mu_v(x^*) \le \mu_v(y)$ for every efficient $y$, so $\mu_v$ has a minimum over the efficient payoff vectors, the least-core value $\varepsilon_0(v)$;
2. hence the [least core](least-core.md), the set of such $x^*$, is nonempty.

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
