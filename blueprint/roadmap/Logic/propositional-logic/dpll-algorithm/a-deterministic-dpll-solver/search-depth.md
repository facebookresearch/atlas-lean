# Termination of deterministic DPLL search

For every finite CNF formula $F$, every branch of the [deterministic DPLL procedure](dpll.md) reaches a return after at most $n$ recursive edges, where $n$ is the number of distinct variables occurring in $F$. The root is at depth zero.

The input is an ordered list of clauses, each an ordered list of signed propositional variables. There are no binders. After the tests for the empty formula and an empty clause, the procedure restricts by the first unit literal if one exists; otherwise it splits on the first occurring variable. On either kind of recursive edge the chosen variable occurs in the current formula, and [restriction strictly decreases its variable count](../../conjunctive-normal-form/card-vars-restrict-lt.md). Equivalently, the [fuelled procedure](decide-with-fuel.md) starts with $n$ and each call uses one less. There are at most two children per call, so bounded depth gives a finite evaluation. This is a termination statement, independent of which Boolean is returned.

## Depends on

- [The DPLL procedure](dpll.md)

## Proof depends on

- [DPLL with a fuel budget](decide-with-fuel.md)
- [Restriction reduces the number of variables](../../conjunctive-normal-form/card-vars-restrict-lt.md)

## Sources

- M. Fredrikson, [*Satisfiability & DPLL*](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf), Lecture 13, §3, termination argument following `sat`, and §5, recursive `dpll` algorithm.
- [`decideWithFuel` and `dpll`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Algorithms/SAT/DPLL/Solver.lean#L89-L109), recursive clauses and initial fuel; [`CNF.card_vars_restrict_lt`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Logics/Propositional/CNF/Restriction.lean#L197-L201).
