# Error of in-place value iteration and of its greedy policy

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with finitely many states, a finite nonempty set of actions, real rewards $r(s,a)$ and [stochastic](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md) transition probabilities $p(s'\mid s,a)$, let $0\le\gamma<1$, let $V^*$ be the [optimal value](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md) and $Q^*(s,a)=r(s,a)+\gamma\sum_{s'}p(s'\mid s,a)V^*(s')$. Norms are maxima over the pairs or the states.

For a set $K$ of state-action pairs, an *in-place sweep* over $K$ takes the pairs of $K$ one after the other, in some order, and replaces the entry $Q(s,a)$ by

$$
r(s,a)+\gamma\sum_{s'}p(s'\mid s,a)\max_{a'}Q(s',a'),
$$

computed from the current entries; the entries outside $K$ do not change.

1. If $Q=Q^*$ outside $K$, then $N$ in-place sweeps over $K$, starting from $Q$, end with a table $Q_N$ such that $\lVert Q_N-Q^*\rVert\le\gamma^N\lVert Q-Q^*\rVert$.
2. If $\lVert Q-Q^*\rVert\le\beta$ and the policy $\pi$ chooses in every state $s$ an action that maximizes $Q(s,\cdot)$, then

$$
0\le V^*(s)-V^\pi(s)\le\frac{2\beta}{1-\gamma}\qquad\text{for every state }s .
$$

For estimates of $V^*$ instead of $Q^*$ see [Loss of a greedy policy for an approximate value](../../../greedy-policies-of-approximate-values/optimal-value-sub-policy-value-greedy-le.md).

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Optimal value of a discounted Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Value of a policy](../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

- [Bellman optimality operator](../../../../../heuristic-search-and-planning/value-iteration/bellman.md) and [the optimal value solves the Bellman optimality equation](../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md): $V^*(s)=\max_aQ^*(s,a)$.
- [Action values are $\gamma$-Lipschitz in the value estimate](../../../../../heuristic-search-and-planning/value-iteration/abs-q-value-sub-le.md): if $|W-W'|\le d$ pointwise then $\bigl|r(s,a)+\gamma\sum_{s'}p(s'\mid s,a)W(s')-r(s,a)-\gamma\sum_{s'}p(s'\mid s,a)W'(s')\bigr|\le\gamma d$.
- A finite maximum is at least each term and at most any common upper bound of the terms, so maxima over the actions of two tables within $d$ of each other are within $d$ (Mathlib, `Finset.le_sup'`, `Finset.sup'_le`, `abs_sub_le_iff`); a finite maximum is attained, which gives an optimal action $a^*$ with $Q^*(s,a^*)=V^*(s)$ (Mathlib, `Finset.exists_mem_eq_sup'`).
- [Bellman operator of a policy](../../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md) and [a policy's value satisfies its Bellman equation](../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md): $V^\pi(s)=r(s,\pi(s))+\gamma\sum_{s'}p(s'\mid s,\pi(s))V^\pi(s')$.
- [A policy's Bellman operator is $\gamma$-Lipschitz in the sup norm](../../../../../heuristic-search-and-planning/value-iteration/abs-policy-bellman-sub-le.md): applied to $V^*$ and $V^\pi$, which differ by at most $x$ at every state, it gives $|(T_\pi V^*)(s)-(T_\pi V^\pi)(s)|\le\gamma x$, where $(T_\pi V^*)(s)=Q^*(s,\pi(s))$ and $(T_\pi V^\pi)(s)=V^\pi(s)$.
- [No deterministic policy beats the optimal value](../../../../../heuristic-search-and-planning/value-iteration/policy-value-le-optimal-value.md): the lower bound $0$.
- Induction on the number of sweeps, starting from $Q_0=Q$ with $\gamma^0=1$, and on the position in a sweep, with $\gamma^N\cdot\gamma=\gamma^{N+1}$ (Mathlib, `pow_zero`, `pow_succ`); for item 2, $x\le2\beta+\gamma x$ with $\gamma<1$ gives $x\le2\beta/(1-\gamma)$ (Mathlib, `le_div_iff₀`).

## Expansion

- Formalize the error bounds for in-place value iteration and its greedy policy.

## Sources

- ATLAS, [Value iteration](../../../../../heuristic-search-and-planning/value-iteration/value-iteration.md), for the iteration with simultaneous updates only. In-place sweeps are defined here, and the bounds are derived here.
- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, p. 2420, Proposition 3, for item 2, and Proposition 4, for the number of iterations of value iteration (not read; unverified). Item 1, for in-place sweeps over a set of pairs, and the proofs of both items are derived here.
