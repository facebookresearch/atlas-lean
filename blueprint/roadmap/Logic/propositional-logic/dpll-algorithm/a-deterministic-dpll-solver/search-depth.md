# Fuel suffices for deterministic DPLL search

Let $F$ be a finite CNF formula with $n$ distinct variables. When the [deterministic DPLL procedure](dpll.md) runs on $F$, every call of [DPLL with a fuel budget](decide-with-fuel.md) at depth $d$, the root at depth zero, has fuel $n-d$ and is made on a formula with at most $n-d$ distinct variables. So every branch has at most $n$ recursive edges, and a call with fuel $0$ is made on a formula whose clauses are all empty, where the fuel-$0$ answer (true exactly when there are no clauses) agrees with the tests for the empty formula and an empty clause.

The procedure takes an ordered list of clauses, each an ordered list of signed variables. With positive fuel, after those two tests it restricts by the first unit literal if one exists, and otherwise splits on the first occurring variable. On either kind of recursive edge the chosen variable occurs in the current formula, so [restriction strictly lowers the number of distinct variables](../../conjunctive-normal-form/card-vars-restrict-lt.md) while the fuel drops by one. This is the termination argument for the same recursion without fuel: the fuel never runs out while a variable remains.

## Sources

- M. Fredrikson, [*Satisfiability & DPLL*](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf), Lecture 13, §3, termination argument following `sat`, and §5, recursive `dpll` algorithm.
