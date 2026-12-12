# Monotone circuits for domain-consistent satisfiability

Consider a family of constraints on nonempty finite lists of variables with finite initial domains. Suppose their domain consistency propagators have CNF decompositions bounded in size by one polynomial in the number $m$ of initial variable–value pairs. Then there is a polynomial $q$ such that each constraint has a monotone Boolean circuit with at most $q(m)$ gates that returns $1$ exactly when the current domains admit a satisfying assignment. The circuit inputs are the $m$ bits recording which values remain; its last gate is its output, and input gates are counted in the size.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)
- [Generalized arc consistency](../generalized-arc-consistency.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [From a propagator decomposition to its checker](propagator-to-checker.md)
- [Polynomial CNF decompositions and monotone circuits](checker-circuit-equivalence.md)

## Proof sketch

Domain consistency retains only values occurring in a solution and never removes a value in a solution. The induced checker therefore detects precisely the domains with no solution. Theorem 1 converts the propagator decomposition into a checker decomposition, using the width-three conversion for long clauses. Theorem 2 supplies a monotone circuit for that checker.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §2, Definition 1 and equation (1), §3, Theorem 1 and footnote 2, §4, Theorem 2, and the application in the proof of Corollary 4, pp. 413–418.
