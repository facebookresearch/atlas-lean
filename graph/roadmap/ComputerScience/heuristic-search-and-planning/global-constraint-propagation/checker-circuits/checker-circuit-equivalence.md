# Polynomial CNF decompositions and monotone circuits

Fix a family of finite-domain consistency checkers. A member with $m$ initial variable–value pairs has $m$ input bits: $b_{i,j}=1$ exactly when value $j$ remains in the domain of variable $i$. Its checker value is $0$ when it detects failure and $1$ otherwise. The following are equivalent:

1. There is a polynomial $p$ such that every member has a CNF decomposition with at most $p(m)$ literal occurrences. Unit propagation never forces an input or produces the empty clause and forces the designated output false exactly when the checker returns $0$.
2. There is a polynomial $q$ such that every member has a monotone Boolean circuit with at most $q(m)$ gates computing its checker value on every domain vector.

In the flat circuit convention the gates are in dependency order; each is an input, an AND, or an OR, and the last gate is the output. An empty AND is true and an empty OR is false. The size includes the input gates. Each size bound is one polynomial for the whole family; no uniform circuit construction is required.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [Unit propagation at the output of a monotone circuit](tseitin-output.md)
- [Clause normalization on failure derivations](failure-clause-normal-form.md)
- [Layers of the unit-propagation circuit](propagation-layers.md)
- [Fan-in and output conventions for checker circuits](circuit-conventions.md)

## Proof sketch

For circuits to clauses, the authors encode the gates with Tseitin clauses and use the output test under partial inputs (Lemma 1). For clauses to circuits, they normalize the checker decomposition and simulate successive rounds of unit propagation with AND and OR gates (Lemmas 2–4). Only polynomial size, not a particular number of rounds, enters the equivalence.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §2 (domain bits and monotone circuits), Definition 5, and §4, Theorem 2 with the conclusion of its proof, pp. 413–417.
