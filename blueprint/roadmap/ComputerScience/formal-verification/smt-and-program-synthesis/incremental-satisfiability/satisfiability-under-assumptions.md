# Satisfiability under temporary assumptions

Fix a solver context with asserted formulas $F$ and a finite list $L$ of literals, each a declared or defined Boolean constant or its negation. The SMT-LIB 2.6 query `check-sat-assuming` asks whether a model of the context's logic satisfies $F$ together with every literal in $L$. The list may be empty. It changes no assertion in the context.

A `sat` answer asserts that such a model exists; `unsat` asserts that none exists. `unknown` is an inconclusive answer, not a third truth value. For example, if the only assertion is $p\lor q$, assumptions $\neg p,\neg q$ give an unsatisfiable query, but a subsequent assumption-free query is satisfiable.

## Depends on

- [Background theories in typed first-order logic](../../../../Logic/first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

None.

## Sources

- C. Barrett, P. Fontaine and C. Tinelli, [*The SMT-LIB Standard*, version 2.6, release 2024-09-20](https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf), §4.2.5.
