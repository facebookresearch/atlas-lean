# Scherrer's iteration bound for Howard's policy iteration

Let a discounted Markov decision process have $n\ge 1$ states, a nonempty finite set
$A_i$ of actions at each state $i$, stochastic transitions and real transition rewards.
Put $m=\sum_i |A_i|$ and let $0<\gamma<1$ be the discount factor.

From any deterministic stationary policy, Howard's policy iteration reaches a policy
whose value equals the optimal value in every state after at most

$$
(m-n)\left\lceil\frac{1}{1-\gamma}\log\left(\frac{1}{1-\gamma}\right)\right\rceil
$$

iterations, where $\log$ is the natural logarithm. One iteration counts a simultaneous
update of all states with positive gain, not a separate step per changed action.

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Policy iteration](../policy-iteration/policy-iteration.md)
- [Value of a policy](../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../value-iteration/optimal-value.md)

## Proof depends on

- [One step of Howard's policy iteration contracts the value error](howard-value-error.md)
- [The value difference is the value of the averaged advantage](../../machine-learning/reinforcement-learning/performance-difference-lemma/stoch-value-sub-eq-mrp-value.md)
- [The optimal value solves the Bellman optimality equation](../value-iteration/bellman-optimal-value.md)
- [No deterministic policy beats the optimal value](../value-iteration/policy-value-le-optimal-value.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–2 for the setting and rule, §2, Theorem 3 for the bound, §7 for the proof. Lemma 10 on p. 7 gives the value difference identity for deterministic policies with state-dependent action sets.
- B. Scherrer, [journal edition](https://doi.org/10.1287/moor.2015.0753), Mathematics of Operations Research 41(3) (2016), pp. 758–774 (not read; unverified).
