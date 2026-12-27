# Reduced costs and value differences for policy bases

In the discounted occupancy program with unit weight at every state, let $\pi,\sigma$
be deterministic stationary policies, $x^\pi,x^\sigma$ their basic solutions and
$V^\pi,V^\sigma$ their values. There are finitely many states and actions, at least
one state and at least one action per state, with common discount $0\le\gamma<1$.
For an action $a$ admissible at state $i$ with real reward $r_a$ and next-state
probabilities $p_{aj}$, its reduced cost in the maximizing program at $\pi$ is its
advantage

$$
d^\pi_a=r_a+\gamma\sum_j p_{aj}V^\pi(j)-V^\pi(i).
$$

It vanishes on the actions of $\pi$, and all reduced costs are nonpositive if $\pi$
is optimal. The change of objective is

$$
\sum_a d^\pi_a x^\sigma_a
=\sum_a r_a(x^\sigma_a-x^\pi_a)
=\sum_i\big(V^\sigma(i)-V^\pi(i)\big).
$$

Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Policy bases of the discounted occupancy program](discounted-policy-bases.md)
- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Advantage function](../../../machine-learning/reinforcement-learning/performance-difference-lemma/advantage.md)
- [Simplex dictionary, reduced costs, and pivot step](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/simplex-dictionary-and-reduced-costs.md)

## Proof depends on

- [A policy's value satisfies its Bellman equation](../../value-iteration/policy-bellman-policy-value.md)

## Sources

- I. Post and Y. Ye, [*The simplex method is strongly polynomial for deterministic Markov decision processes*](https://arxiv.org/pdf/1208.5083v2), arXiv:1208.5083v2 (2013), §2, pp. 3–5, (1)–(5), Definition 2.4 and Lemma 2.5. The paragraph before Definition 2.4 identifies the largest positive gain rule with a single simplex pivot. The arXiv listing states the paper appeared in SODA 2013 (arXiv:1208.5083v2, listing read 20 December 2026).
