# Proper-clause satisfiability probability

For $n,k\in\mathbb N$, a proper $k$-clause on $[n]$ is a function from the $n$ variables to optional Boolean signs with exactly $k$ nonempty entries. An ordered formula of length $m$ is a list indexed by $[m]$ of such clauses, allowing repetitions. An assignment satisfies a clause if it agrees with at least one of its specified signs; the formula is satisfiable if one assignment satisfies every clause.

The proper-clause satisfiability probability $p(n,k,m)$ is, for $k=3$, the [satisfiability probability of random 3-SAT](../random-3-sat-threshold/sat-prob.md), and, for $k\ne 3$, the real quotient of the number of satisfiable ordered formulas by the number of ordered formulas, with totalized division ($x/0=0$).
