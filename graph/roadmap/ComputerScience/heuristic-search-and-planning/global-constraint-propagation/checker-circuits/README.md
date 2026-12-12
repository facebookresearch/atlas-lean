# CNF decompositions and monotone circuits

A consistency checker reads the remaining domains and reports failure. There are two ways to implement the same test: propagate clauses until an output variable is forced false, or evaluate an AND–OR circuit on the bits for the remaining values. Bessiere, Katsirelos, Narodytska and Walsh compare the sizes of these representations.

## From propagation to a failure test

- [From a propagator decomposition to its checker](propagator-to-checker.md)

The forward conversion reports a propagation failure with an output literal instead of a contradiction. If the propagator decomposition already contains the empty clause, propagation fails on every domain. In this case the checker decomposition is just the unit clause $\neg z$: it sets the output false without forcing an input.

Theorem 1 also describes the reverse construction: a copy of the checker tests each restriction to one value. The application to domain consistency below uses only the forward direction.

## From gates to clauses

- [Tseitin encoding of a binary monotone circuit](tseitin-gate-encoding.md)
- [Tseitin propagation on a complete input](complete-input-evaluation.md)
- [Unit propagation at the output of a monotone circuit](tseitin-output.md)

## From clauses to gates

- [Removing negative input literals from a checker](positive-input-clauses.md)
- [Auxiliary polarities on false-only failure inputs](auxiliary-polarities.md)
- [Clause normalization on failure derivations](failure-clause-normal-form.md)
- [Layers of the unit-propagation circuit](propagation-layers.md)
- [Fan-in and output conventions for checker circuits](circuit-conventions.md)

## Equivalence and application

- [Polynomial CNF decompositions and monotone circuits](checker-circuit-equivalence.md)
- [Monotone circuits for domain-consistent satisfiability](domain-consistency-to-circuits.md)

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §§3–5. [Preprint version](https://arxiv.org/abs/0905.3757v1); theorem and lemma numbers here follow the proceedings.
