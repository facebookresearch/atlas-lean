# Policy bases of the discounted occupancy program

Consider a finite Markov decision process with $n\ge 1$ states. The $m$ admissible
state-action pairs are indexed by actions $a$, grouped into nonempty sets $A_i$ by
source state $i$. Action $a$ pays $r_a\in\mathbb R$ and moves to $j$ with probability
$p_{aj}\ge 0$, where $\sum_j p_{aj}=1$. For a common discount $0\le\gamma<1$,
consider the linear program

$$
\max_x\ \sum_a r_a x_a,\qquad
x\ge 0,\qquad \sum_{a\in A_j}x_a-\gamma\sum_a p_{aj}x_a=1\quad\text{for each }j.
$$

Its feasible bases are exactly the selections of one action per state, that is,
deterministic stationary policies. The basic solution $x^\pi$ of policy $\pi$ is zero
off its selected actions. On them it has components

$$
x^\pi_{\pi(i)}=\big[(I-\gamma P_\pi^\top)^{-1}\mathbf 1\big]_i\ge 1,
\qquad (P_\pi)_{ij}=p_{\pi(i)j},
$$

where $I$ is the identity and $\mathbf 1$ is the all-ones vector on states.
The program is nondegenerate, with one vertex per policy and one policy per vertex.
Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Dual Feasible](../dual-feasible.md)
- [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md)

## Proof depends on

- [Transition Matrix mem row Stochastic](../../../machine-learning/reinforcement-learning/greedy-policies-of-approximate-values/transition-matrix-mem-row-stochastic.md)
- [Invertibility of `1 - c • P` for a stochastic matrix `P`](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-unit-one-sub-smul-of-mem-row-stochast.md)
- [The Abel resolvent of a stochastic matrix is stochastic](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/smul-inv-one-sub-smul-mem-row-stochastic.md)

## Sources

- I. Post and Y. Ye, [*The simplex method is strongly polynomial for deterministic Markov decision processes*](https://arxiv.org/pdf/1208.5083v2), arXiv:1208.5083v2 (2013), §2, pp. 3–5, Definition 2.2, (2)–(3) and Lemma 2.3. Section 2 includes stochastic transitions. Its policy matrix uses columns for the current states, hence the transpose here. The arXiv listing states the paper appeared in SODA 2013 (arXiv:1208.5083v2, listing read 20 December 2026).
