# Schöning's random-walk trial

Let $n \in \mathbb{N}$ and let $\varphi$ be a CNF formula, a list of clauses each given as a list of literals $(x, b)$, in which every variable $x$ is less than $n$, so that the variables are among $0, 1, \dots, n-1$. An assignment $a \in \{0,1\}^n$ gives variable $i$ the value $a_i$. One **Schöning trial** draws such an assignment $a$ uniformly at random and runs the following walk from $a$ with at most $3n$ flips, returning either a satisfying assignment (success) or nothing (failure).

A step of the walk first checks the current assignment, even when no flips are left. If it satisfies $\varphi$, the walk stops and returns it. Otherwise let $C$ be the first clause of $\varphi$, in list order, that the assignment falsifies. If no flips are left, or if $C$ is empty, the walk fails. Otherwise it picks a position in the list of literals of $C$ uniformly at random, so that a literal occurring several times in $C$ counts once per occurrence, flips the value of that literal's variable, and continues with one flip fewer.

So both the initial assignment and the assignment after the last allowed flip are checked. The definition needs no bound on the clause width; it applies in particular when every clause has at most $k$ literals.

## Remarks

The source's claims beyond the statement above. Schöning's procedure (Section 2) lets each step use any clause falsified by the current assignment, not necessarily the first, and tests the assignment at the start of each of its $3n$ iterations, so the assignment reached by the last flip is not tested there.

## Sources

- U. Schöning, "A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems", 40th IEEE Symposium on Foundations of Computer Science (FOCS), 1999, Section 2 (the probabilistic procedure).
