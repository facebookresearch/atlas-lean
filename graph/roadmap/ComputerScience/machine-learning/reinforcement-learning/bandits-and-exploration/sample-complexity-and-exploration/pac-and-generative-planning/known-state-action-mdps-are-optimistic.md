# Known state-action MDPs are optimistic

Let $M$ be a finite [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with states $\mathcal S$, actions $\mathcal A$, reward distributions on $[0,1]$ with means $r(s,a)$, transition laws $p(\cdot\mid s,a)$ and discount $0\le\gamma<1$. Let $U\colon\mathcal S\times\mathcal A\to[0,1/(1-\gamma)]$. For a set $K$ of state-action pairs, the *known state-action MDP* $M_K$ has the states of $M$ and one more state $z_{s,a}$ for each pair $(s,a)\notin K$. It has the rewards and transitions of $M$ on the pairs in $K$; a pair $(s,a)\notin K$ pays $(1-\gamma)U(s,a)$ and moves to $z_{s,a}$, which every action keeps in place with the same reward.

Let $Q^*_M$ and $Q^*_{M_K}$ be the optimal action values. For every $K$ and every state $s$ and action $a$ of $M$:

1. $0\le Q^*_{M_K}(s,a)\le\dfrac1{1-\gamma}$, and $Q^*_{M_K}(s,a)=U(s,a)$ if $(s,a)\notin K$;
2. if moreover $Q^*_M(s',a')\le U(s',a')$ for all pairs $(s',a')$, then $Q^*_M(s,a)\le Q^*_{M_K}(s,a)$; in particular the optimal value of $M_K$ is then at least that of $M$ in every state of $M$.

Item 1 holds for every model of this form, for example one with estimated rewards and transition laws on the pairs in $K$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Optimal value of a discounted Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [The optimal value solves the Bellman optimality equation](../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)
- [Action values are monotone in the value estimate](../../../../../heuristic-search-and-planning/value-iteration/q-value-mono.md)
- [Value iteration converges](../../../../../heuristic-search-and-planning/value-iteration/tendsto-value-iteration.md)

## Expansion

A good expansion compares the optimal values of $M$ with one Bellman update in $M_K$ and iterates the update.

## Sources

- ATLAS, [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md), for the known state-action MDP only. The statement is derived here.
- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, Section 3.2, pp. 2431–2432, the third inequality in the verification of Condition 1 in the proof of Theorem 11, for the use of this step (not read; unverified). The form given here and its proof are derived here.
