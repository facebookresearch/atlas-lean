# The discounted circuit test

Let $C$ be a nonempty monotone Boolean circuit with assigned input bits, listed in topological order and with two input wires per AND or OR gate. Build a Markov decision process with one state per entry and a zero-reward absorbing state. At an input, move to the absorbing state, earning $-1$ for a false bit and $0$ for a true bit. At an OR gate, choose either input wire; at an AND gate, sample either wire with probability $1/2$. Gate transitions earn zero reward.

Let $s_0$ be the last circuit entry. For $0<\gamma<1$, the maximum expected discounted reward from $s_0$ is at least zero if and only if the circuit output is true. The discounted reward of a trajectory is $\sum_{t\ge0}\gamma^t r_t$, where $r_t$ is the reward at stage $t$; the maximum is over policies choosing an action from the current state and time. The threshold is zero in both the discounted test and its undiscounted finite-horizon counterpart.

## Depends on

- [The circuit MDP](../pt-mdp.md)
- [Its start state](../pt-start.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Fan-in exactly two](../is-fan-in-two.md)
- [Circuit evaluation](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Optimal discounted value](../../value-iteration/optimal-value.md)

## Proof depends on

- [The circuit MDP is stochastic](../pt-mdp-stochastic.md)
- [The finite-horizon circuit test](../pt87-finite-horizon-iff.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), pp. 444–445: §2 defines the discounted sum; the proof of Theorem 1 gives the zero-cost circuit test and applies the construction to discounting. Here reward is minus their cost.
