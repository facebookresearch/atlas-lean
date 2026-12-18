# Fan-in and output conventions for checker circuits

Relate the circuit conventions in the checker equivalence. The gate-clause encoding uses binary AND and OR gates, while the simulation of unit propagation takes a disjunction over the clause's positive literals and a conjunction over clauses that force the same literal. For a well-formed, nonempty flat circuit the output is its last gate; input gates count toward its size. An expansion should account for fan-in reduction at polynomial cost, repeated uses of an input, empty and singleton argument lists, and an output that is itself an input. A checker decomposition needs an output distinct from the input variables.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Circuits of fan-in at most two](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [Tseitin encoding of a binary monotone circuit](tseitin-gate-encoding.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §2 (Boolean circuits), §3, Definition 5, and §4, Definition 6 and the construction in Lemma 4, pp. 413–417.
