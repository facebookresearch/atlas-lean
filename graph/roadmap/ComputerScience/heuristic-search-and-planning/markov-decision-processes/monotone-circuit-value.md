# Monotone circuit value with fan-in two

The monotone circuit value problem takes a nonempty list of gates in evaluation order, with a Boolean value supplied for each input. An input has that value. Every other gate takes the AND or the OR of two earlier gate values. The output is the last gate's value. The problem accepts exactly the circuits with true output.

Use the [circuit value](../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/cvp-dec.md) encoding of triples $(n,C,x)$: $n$ is the number of input variables, $C$ is the gate list and $x$ is the list of $n$ input bits. Number variables and gates from zero. At position $j$ the allowed gate records are:

- $(0,[i])$ for an input with value $x_i$, where $i<n$;
- $(3,[u,v])$ for an AND, or $(4,[u,v])$ for an OR, where $u,v<j$.

All indices are natural numbers. The two references may coincide. Reject all other bitstrings, including encodings of empty circuits or circuits containing negations.

## Depends on

- [The Circuit Value Problem](../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/cvp-dec.md)
- [Decoding a gate from its kind and references](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac-gate-of-pair.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Fan-in exactly two](is-fan-in-two.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

None.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, p. 444 (the circuit value problem, with the input bits written directly at the input gates). <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995, §6.2, pp. 76, 78–79, and Problems A.1.2–A.1.3, pp. 121–122 (topological ordering and monotone gates with supplied inputs). The numeric tags above follow the linked gate encoding. <https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf>
