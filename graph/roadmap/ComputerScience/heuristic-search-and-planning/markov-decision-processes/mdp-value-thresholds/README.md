# MDP value thresholds

How hard is it to decide whether a policy can earn a given expected reward from one initial state? Two P-completeness results answer this question for explicit finite Markov decision processes:

- [Finite-horizon value thresholds](finite-horizon-p-completeness.md) use an undiscounted sum over a unary number of stages. Backward induction gives the upper bound.
- [Discounted value thresholds](discounted-p-completeness.md) use an infinite sum with a rational discount strictly between zero and one. Linear programming gives the upper bound.

Papadimitriou and Tsitsiklis use the same circuit to prove both lower bounds. Start at the output. At an OR gate the controller chooses a wire; at an AND gate chance chooses one of the two wires with equal probability. A false input costs one, a true input costs nothing, and both lead to a cost-free absorbing state. A true circuit lets the controller avoid all false inputs; a false circuit does not. The test is whether optimal cost is at most zero, or equivalently whether optimal reward is at least zero when reward is minus cost.

- [Monotone circuit value is P-complete](monotone-circuit-value.md)
- [Encoding the circuit process](circuit-process-encoding.md)
- [The discounted circuit test](discounted-circuit-test.md)
- [Bit complexity of finite-horizon backward induction](backward-induction-bit-cost.md)

The [finite-horizon circuit test](../pt87-finite-horizon-iff.md) gives the corresponding undiscounted equivalence.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), 441–450, §2 and Theorem 1, pp. 443–445.
- M. L. Littman, T. L. Dean and L. P. Kaelbling, [*On the Complexity of Solving Markov Decision Problems*](https://arxiv.org/pdf/1302.4971), UAI 1995, §§2–4.1. Their §3 attributes P-completeness under the expected-cost-to-target, discounted and average-cost criteria to Papadimitriou and Tsitsiklis; §4.1 gives the discounted linear program.
