# Scherrer's iteration bound for Howard's policy iteration

Let a discounted Markov decision process have $n\ge 1$ states, a nonempty finite set
$A_i$ of actions at each state $i$, stochastic transitions and real transition rewards.
Put $m=\sum_i |A_i|$, the number of admissible state-action pairs, and take $0<\gamma<1$.

For the current policy $\pi$, use its exact value $V^\pi$ to compute the action values
$Q^\pi(i,a)$ over $a\in A_i$. At every state where the maximum exceeds $V^\pi(i)$,
choose any maximizing action. Switch in all such states at once and keep every other
action, including an incumbent tied for the maximum. Stop when no switch is possible,
without counting the final test.

From any deterministic stationary policy, Howard's policy iteration reaches a policy
whose value equals the optimal value in every state after at most

$$
(m-n)\left\lceil\frac{1}{1-\gamma}\log\left(\frac{1}{1-\gamma}\right)\right\rceil
$$

iterations, where $\log$ is the natural logarithm. One iteration counts a simultaneous
update of all states with positive gain, not a separate step per changed action.

Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)

## Proof depends on

- [Transition Matrix mem row Stochastic](../../../machine-learning/reinforcement-learning/greedy-policies-of-approximate-values/transition-matrix-mem-row-stochastic.md): the policy transition matrix $P_\pi$.
- [The Abel resolvent of a stochastic matrix is stochastic](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/smul-inv-one-sub-smul-mem-row-stochastic.md): for $u=1-\gamma$, the inverse $(I-\gamma P_\pi)^{-1}$ is entrywise nonnegative with induced max norm $1/(1-\gamma)$.
- [One step of Howard's policy iteration contracts the value error](howard-value-error.md): permanent exclusion of a nonoptimal action after at most $\lceil\log(1/(1-\gamma))/(1-\gamma)\rceil$ updates from a nonoptimal policy.
- [Policy Value sub eq mrp Value residual](../../../machine-learning/reinforcement-learning/greedy-policies-of-approximate-values/policy-value-sub-eq-mrp-value-residual.md)
- [The value difference is the value of the averaged advantage](../../../machine-learning/reinforcement-learning/performance-difference-lemma/stoch-value-sub-eq-mrp-value.md)
- [The optimal value solves the Bellman optimality equation](../../value-iteration/bellman-optimal-value.md)
- [No deterministic policy beats the optimal value](../../value-iteration/policy-value-le-optimal-value.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–2 for the setting and rule, §2, Theorem 3 for the bound, p. 8 immediately before §5 for the nonnegative resolvent and its norm, §7, p. 9 for permanent elimination. Lemma 10 on p. 7 gives the value difference identity for deterministic policies with state-dependent action sets. The arXiv listing names Mathematics of Operations Research (INFORMS, 2016) as the paper's venue (arXiv:1306.0386v4, listing read 20 December 2026).
- B. Scherrer, [journal edition](https://doi.org/10.1287/moor.2015.0753), Mathematics of Operations Research 41(3) (2016), pp. 758–774 (not read; unverified).
