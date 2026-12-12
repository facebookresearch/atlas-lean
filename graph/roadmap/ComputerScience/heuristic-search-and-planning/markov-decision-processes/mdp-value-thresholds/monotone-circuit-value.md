# Monotone circuit value is P-complete

An instance is a nonempty, topologically ordered list of Boolean circuit entries. Each entry is either an input with its assigned bit, or a binary AND or OR gate with two references to earlier entries. Its value is its input bit or the indicated Boolean operation on the two referenced values, respectively. The circuit value is the value of the last entry. Deciding whether it is true is P-complete under log-space many-one reductions.

Greenlaw, Hoover and Ruzzo's reduction from ordinary circuit value supplies each input bit and its complement. It represents every original gate by two wires carrying its value and the opposite value: an AND on the value wires is paired with an OR on the complement wires, and conversely for OR. A NOT gate interchanges the roles of the wires. Thus the new circuit needs no internal negations.

## Depends on

- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Fan-in exactly two](../is-fan-in-two.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [The Circuit Value Problem is P-complete](../../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/cvp-p-complete.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), §2, pp. 443–444 (log-space reductions and the P-complete last-gate problem).
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, [*Limits to Parallel Computation: P-Completeness Theory*](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf), Oxford University Press, 1995, §6.2, Theorems 6.2.1–6.2.2, especially the paired-wire proof attributed to Goldschlager.
