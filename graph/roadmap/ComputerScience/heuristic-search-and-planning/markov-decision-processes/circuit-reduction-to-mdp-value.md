# From monotone circuit value to MDP value thresholds

There is a log-space many-one reduction from [monotone circuit value with fan-in two](monotone-circuit-value.md) to each of the [MDP value-threshold problems](mdp-value-threshold-problems.md). Both reductions can use the same process and threshold on a valid circuit with $k$ gates:

- Start in the state of the last gate in [the circuit MDP](pt-mdp.md). At an OR the controller chooses a predecessor. At an AND a fair coin selects one of the two references. An input pays $-1$ if false and $0$ if true, then leads to a zero-reward absorbing state. All other rewards are zero.
- Use threshold $0$. For the finite-horizon problem give $H=k+1$ in unary, counting times $0$ through $k$. For the discounted problem give a rational discount $\gamma$ with $0<\gamma<1$.

In either case the optimal value from the start is at least zero if and only if the last gate is true. The reductions are total on bitstrings: malformed circuit encodings must have rejecting images.

## Depends on

- [Monotone circuit value with fan-in two](monotone-circuit-value.md)
- [MDP value-threshold problems](mdp-value-threshold-problems.md)
- [Log-space many-one reductions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)
- [The PT87 MDP of a circuit](pt-mdp.md)
- [Start state of the PT87 MDP](pt-start.md)

## Proof depends on

- [The PT87 MDP is stochastic](pt-mdp-stochastic.md)
- [Correctness of the PT87 reduction for Markov policies](pt87-finite-horizon-policy-iff.md): the finite-horizon case
- [Optimality of stationary policies](../optimality-of-stationary-policies/is-greatest-markov-value.md): comparison with all Markov policies for the discounted case
- [Bellman equation for the optimal value](../value-iteration/bellman-optimal-value.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, pp. 443–444 (reductions and the inclusive horizon), and §3, Theorem 1 and its proof, pp. 444–445 (the construction and the discounted case). The reward convention here negates their costs. <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995, Problem A.8.2, p. 186 (use of the same construction for the discounted objective). <https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf>
