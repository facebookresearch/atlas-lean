# Value bound for a known state-action MDP

Let $M$ be a finite Markov decision process with nonempty state and action sets $X$ and $B$, reward distributions on $[0,1]$, transition laws $T(\cdot\mid s,a)$ and discount $0\le\gamma<1$, and let $V_{\max}$ be a real number with $V^*_M(s)\le V_{\max}$ for every $s\in X$, where $V^*_M$ is the optimal value of $M$ (for the mean rewards). Let $Q:X\times B\to\mathbb R$ be a table of action estimates with

$$c=\max_{(s',a')\in X\times B}Q(s',a')\ge 0,$$

for instance a nonnegative table, and let $K\subseteq X\times B$ be any set of known pairs, possibly empty or all of $X\times B$. Let $M_K$ be the known state-action MDP built from $M$, $Q$ and $K$.

**Lemma.** For every original state $s\in X$, the optimal value of $M_K$ satisfies

$$V^*_{M_K}(s)\le V_{\max}+c.$$

In particular $V^*_{M_K}(s)\le 2V_{\max}$ when $0\le Q\le V_{\max}$.

## Depends on

- [Known state-action MDP](known-state-action-mdp.md)
- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [Value of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Bellman operator of a policy](../../../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [A policy's Bellman operator is monotone](../../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-mono.md)
- [A policy's Bellman operator is a contraction](../../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-contracting.md)
- [A greedy policy for the optimal value is optimal](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-greedy.md)
- [No deterministic policy beats the optimal value](../../../../../../heuristic-search-and-planning/value-iteration/policy-value-le-optimal-value.md)

## Sources

- A. L. Strehl, L. Li and M. L. Littman, [Reinforcement Learning in Finite MDPs: PAC Analysis](https://www.jmlr.org/papers/volume10/strehl09a/strehl09a.pdf), *Journal of Machine Learning Research* 10 (2009), 2413–2444, §1.2 (rewards in $[0,1]$, p. 2416), §1.3 (nonnegative heuristic values, p. 2417) and §3.1, Lemma 9 with its proof (pp. 2426–2427).
