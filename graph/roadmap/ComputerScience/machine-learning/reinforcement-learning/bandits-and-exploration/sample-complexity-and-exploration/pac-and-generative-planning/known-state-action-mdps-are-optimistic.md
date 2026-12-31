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

- [Bellman optimality operator](../../../../../heuristic-search-and-planning/value-iteration/bellman.md): $(TV)(s)=\max_a\bigl(r(s,a)+\gamma\sum_{s'}p(s,a,s')V(s')\bigr)$.
- [The optimal value solves the Bellman optimality equation](../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md): $V^*=TV^*$ for $M$ and for $M_K$.
- At an absorbing state $z$ the transition law is the point mass at $z$, so every action value there is $(1-\gamma)U(s,a)+\gamma V(z)$; the maximum of identical values is that value, and $V(z)=(1-\gamma)U(s,a)+\gamma V(z)$ gives $V(z)=U(s,a)$ after cancelling $1-\gamma>0$ (Mathlib, `Finset.sum_ite_eq`, `Finset.sup'_const`, `mul_left_cancel₀`).
- [Q-value of an action](../../../../../heuristic-search-and-planning/value-iteration/q-value.md): $Q^*(s,a)=r(s,a)+\gamma\sum_{s'}p(s'\mid s,a)V^*(s')$.
- [Action values are monotone in the value estimate](../../../../../heuristic-search-and-planning/value-iteration/q-value-mono.md)
- [The Bellman optimality operator is monotone](../../../../../heuristic-search-and-planning/value-iteration/bellman-mono.md): for the increasing value iterates.
- [Value iteration converges](../../../../../heuristic-search-and-planning/value-iteration/tendsto-value-iteration.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md): $M_K$ is finite and stochastic: its transition probabilities are nonnegative with row sums $1$. Its rewards lie in $[0,1]$: the mean of an integrable reward supported in $[0,1]$ under its probability law lies between the integrals of the constants $0$ and $1$ (Mathlib, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_const`), and $0\le(1-\gamma)U\le1$.
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md): for the bounds on the expected next value.
- A finite maximum is at least each term and at most any common upper bound of the terms (Mathlib, `Finset.le_sup'`, `Finset.sup'_le`).
- A sequence that is nondecreasing, or stays in a closed interval, keeps the bound in the limit (Mathlib, `monotone_nat_of_le_succ`, `ge_of_tendsto'`, `le_of_tendsto'`, `tendsto_pi_nhds`).

## Expansion

- Formalize the optimism of known state-action MDPs.

## Sources

- ATLAS, [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md), for the known state-action MDP only. The statement is derived here.
- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, Section 3.2, pp. 2431–2432, the third inequality in the verification of Condition 1 in the proof of Theorem 11, for the use of this step (not read; unverified). The form given here and its proof are derived here.
