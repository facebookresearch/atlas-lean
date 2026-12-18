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

Here $\log$ is the natural logarithm. In each update, the policy becomes greedy for
its current value in all states at once. The stopping test is not an update.

## Expansion

Settle the zero-discount endpoint of the displayed bound, counting only policy changes,
including the case of one available action at every state.

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Policy iteration](../policy-iteration/policy-iteration.md)
- [Policy improvement step](../policy-iteration/improve.md)
- [Greedy policy](../value-iteration/greedy.md)
- [Value of a policy](../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../value-iteration/optimal-value.md)

## Proof depends on

- [Policy improvement theorem](../policy-iteration/policy-value-le-policy-value-improve.md)
- [Scherrer's iteration bound for Howard's policy iteration](howard-iteration-bound.md)

## Sources

- J. Huang, [*Recent Progress on the Complexity of Solving Markov Decision Processes*](https://people.orie.cornell.edu/jh2543/prelimWriteup.pdf), Cornell ORIE survey, §§1.1–1.2, Algorithm 2 in §1.3.3 and §2.3.1, (14) and (19), pp. 14–15. The survey credits (14) to Ye and (19) to Hansen, Miltersen and Zwick.
- Y. Ye, [*The Simplex and Policy-Iteration Methods Are Strongly Polynomial for the Markov Decision Problem with a Fixed Discount Rate*](https://doi.org/10.1287/moor.1110.0516), Mathematics of Operations Research 36(4) (2011), pp. 593–603 (not read; unverified).
- T. D. Hansen, P. B. Miltersen and U. Zwick, [*Strategy Iteration Is Strongly Polynomial for 2-Player Turn-Based Stochastic Games with a Constant Discount Factor*](https://doi.org/10.1145/2432622.2432623), Journal of the ACM 60(1) (2013), Article 1 (not read; unverified).
