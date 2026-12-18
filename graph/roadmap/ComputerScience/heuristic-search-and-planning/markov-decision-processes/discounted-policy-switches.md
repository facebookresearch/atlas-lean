# Switching rules for discounted policy iteration

Let $S$ be a set of $n\ge 1$ states. The finite action set is partitioned into nonempty
sets $A_i$, one for each state $i$. Write $m=\sum_{i\in S}|A_i|$. For each $a\in A_i$,
the transition probabilities $p_{ij}(a)$ are nonnegative and sum to one over $j\in S$.
A transition to $j$ pays a real reward $r(i,a,j)$. Write
$R(i,a)=\sum_j p_{ij}(a)r(i,a,j)$ and take $0<\gamma<1$.

A deterministic stationary policy $\pi$ selects $\pi(i)\in A_i$ at each state. Its value
$V^\pi(i)$ is the expected sum of rewards starting at $i$, with the reward at step $t\ge 0$
weighted by $\gamma^t$. The optimal value is $V^*(i)=\max_\pi V^\pi(i)$.
Define the action value and the largest gain at $i$ by

$$
Q^\pi(i,a)=R(i,a)+\gamma\sum_j p_{ij}(a)V^\pi(j),\qquad
g^\pi(i)=\max_{a\in A_i}Q^\pi(i,a)-V^\pi(i).
$$

Start with any such policy. If no state has positive gain, stop. Otherwise one iteration
replaces the action at each selected state $i$ by any maximizer of $Q^\pi(i,\cdot)$ in $A_i$,
using the same current policy for all selections. Keep all other actions and evaluate the new
policy before the next selection. The two choices of states are:

- **Howard's policy iteration:** select every $i$ with $g^\pi(i)>0$.
- **Simplex-PI:** select just one state attaining $\max_i g^\pi(i)$.

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Value of a policy](../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../value-iteration/optimal-value.md)
- [Q-value of an action](../value-iteration/q-value.md)
- [Greedy policy](../value-iteration/greedy.md)

## Related topics

- [Policy improvement step](../policy-iteration/improve.md): a greedy choice with arbitrary tie breaking.
- [Policy iteration](../policy-iteration/policy-iteration.md): a prescribed number of improvement steps.

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–3: admissible actions and transition rewards, Bellman equations, switchable states and the two choices of the switch set.
