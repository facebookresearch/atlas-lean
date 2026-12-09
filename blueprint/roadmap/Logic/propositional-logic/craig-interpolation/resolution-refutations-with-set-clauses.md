# Resolution refutations with set-valued clauses

Fix a set of propositional variables. A clause is a finite set of signed variables, read as their disjunction; the empty clause is false. A clause is non-tautological if it contains no variable with both signs. For non-tautological clauses $C_1,C_2$ with $x\in C_1$ and $\neg x\in C_2$, their resolvent on $x$ is

$$ (C_1\setminus\{x\})\cup(C_2\setminus\{\neg x\}), $$

provided this set is non-tautological. The premises have been ordered by the sign of the pivot. Duplicate literals denote one set element.

A resolution refutation of a set $F$ of non-tautological clauses is a finite directed acyclic graph whose vertices are non-tautological clauses. Every vertex is either a source labelled by a clause in $F$, or the resolvent of its two predecessors. Edges point from premises to conclusions. The empty clause is the unique sink. A premise may feed more than one inference, and not every clause of $F$ must occur.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, the convention at its start that clauses are non-tautological, resolution immediately before Definition 1 and the definition of a proof of unsatisfiability (Definition 1).
