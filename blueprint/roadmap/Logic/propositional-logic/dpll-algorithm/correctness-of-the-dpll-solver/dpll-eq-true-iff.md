# Correctness of DPLL

For every finite CNF formula $F$, the [deterministic DPLL procedure](../a-deterministic-dpll-solver/dpll.md) returns true if and only if **some** assignment satisfies $F$.

A literal is a pair $(x,b)$ of a natural-number variable and a Boolean polarity. An assignment $v$ maps variables to Booleans. The judgment on the right says that there exists one $v$ such that for each clause $C$ in $F$, some $(x,b)$ in $C$ satisfies $v(x)=b$. Thus the empty list of clauses is satisfiable, but any formula containing an empty clause is not. The output is a Boolean, not a witnessing assignment. This equivalence concerns satisfiability, not truth under every assignment.

## Sources

- [`Cslib.Algorithms.SAT.DPLL.dpll_eq_true_iff`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Algorithms/SAT/DPLL/Correctness.lean#L166-L171), using the number of distinct variables as initial fuel.
- M. Fredrikson, [*Satisfiability & DPLL*](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf), Definitions 2 (satisfiability) and 4 (CNF).
