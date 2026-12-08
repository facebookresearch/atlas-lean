# Unsatisfiable subsets of assumptions

Suppose `check-sat-assuming` has returned `unsat` for assertions $F$ and assumption list $L$. With `:produce-unsat-assumptions` enabled, `get-unsat-assumptions` returns assumptions from $L$ whose conjunction is still unsatisfiable with $F$. It need not return an inclusion-minimal subset, let alone one of minimum cardinality.

For assertions $\neg p$ and assumptions $p,q$, both the singleton $p$ and the full list qualify. An empty list qualifies exactly when the assertions are already inconsistent. A returned subset identifies a smaller question one can replay; by itself it is not a proof of unsatisfiability.

## Depends on

- [Satisfiability under temporary assumptions](satisfiability-under-assumptions.md)

## Proof depends on

None.

## Sources

- C. Barrett, P. Fontaine and C. Tinelli, [*The SMT-LIB Standard*, version 2.6, release 2024-09-20](https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf), §4.2.7, `get-unsat-assumptions`; see also note 49 in Appendix A.
