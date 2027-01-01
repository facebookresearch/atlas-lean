# Iteration bound for Howard's policy iteration including zero discount

The target is the iteration bound (19) in §2.3.1 of Huang's survey, including the
endpoint $\gamma=0$ of the range in §1.2. Consider a finite discounted Markov decision
process with $n\ge 1$ states, nonempty action sets, $m$ state-action pairs, stochastic
transitions, real rewards and $0\le\gamma<1$. Starting from any deterministic stationary
policy, the bound to establish on the number of updates in Howard's policy iteration
before reaching an optimal policy is

$$
(m-n)\left(1+\frac{1}{1-\gamma}\log\frac{n}{1-\gamma}\right).
$$

Here $\log$ is the natural logarithm and $m=\sum_i |A_i|$ for the sets $A_i$ of
admissible actions at the respective states. For the target including $\gamma=0$,
use this rule: given the exact current policy value $V^\pi$, simultaneously switch
to any maximizer of $Q^\pi(i,a)$ over $a\in A_i$ wherever that maximum exceeds
$V^\pi(i)$. Retain the incumbent everywhere else, including on ties. Stop when
there is no positive gain. Count only updates, not the stopping test.
Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Expansion

A source that settles the iteration bound at $\gamma=0$ under this tie rule is still needed.

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)

## Proof depends on

- [A policy's value satisfies its Bellman equation](../../value-iteration/policy-bellman-policy-value.md): at $\gamma=0$, the expected immediate reward of the incumbent.
- [The optimal value solves the Bellman optimality equation](../../value-iteration/bellman-optimal-value.md): at $\gamma=0$, the largest expected immediate reward at each state.
- [Scherrer's iteration bound for Howard's policy iteration](howard-iteration-bound.md): only for $0<\gamma<1$.

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–2 for the positive-gain switching convention at positive discount. The endpoint target uses the same tie rule. The arXiv listing names Mathematics of Operations Research (INFORMS, 2016) as the paper's venue (arXiv:1306.0386v4, listing read 20 December 2026).
- J. Huang, [*Recent Progress on the Complexity of Solving Markov Decision Processes*](https://people.orie.cornell.edu/jh2543/prelimWriteup.pdf), Cornell ORIE survey, §§1.1–1.2, Algorithm 2 in §1.3.3 and §2.3.1, (14) and (19), pp. 14–15. The survey credits (14) to Ye and (19) to Hansen, Miltersen and Zwick.
- Y. Ye, [*The Simplex and Policy-Iteration Methods Are Strongly Polynomial for the Markov Decision Problem with a Fixed Discount Rate*](https://doi.org/10.1287/moor.1110.0516), Mathematics of Operations Research 36(4) (2011), pp. 593–603 (not read; unverified).
- T. D. Hansen, P. B. Miltersen and U. Zwick, [*Strategy Iteration Is Strongly Polynomial for 2-Player Turn-Based Stochastic Games with a Constant Discount Factor*](https://doi.org/10.1145/2432622.2432623), Journal of the ACM 60(1) (2013), Article 1 (not read; unverified).
