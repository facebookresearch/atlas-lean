# Bshouty monotone theory: exact learning of decision trees

Bshouty's monotone theory shows that every Boolean function is exactly learnable from membership and equivalence queries in time polynomial in its DNF size, CNF size and the number of variables, so decision trees are exactly learnable.

**Theorem (Bshouty, 1995).** There is an algorithm that, given $n$ and membership and equivalence queries to an unknown Boolean function $f : \{0,1\}^n \to \{0,1\}$, outputs a representation equivalent to $f$ (a depth-three formula) in time polynomial in $n$, $\mathrm{dnf}(f)$ and $\mathrm{cnf}(f)$, where $\mathrm{dnf}(f)$ and $\mathrm{cnf}(f)$ are the minimum numbers of terms of a DNF and clauses of a CNF for $f$. In particular, decision trees with $s$ leaves are exactly learnable with membership and equivalence queries in time $\mathrm{poly}(n, s)$.

## Expansion

For each assignment $a$, the monotone transformation $x \mapsto x \oplus a$ turns $f$ into a function whose $a$-monotone hull is expressible by few minterms; Bshouty shows that $f$ is the conjunction of its $a$-monotone hulls over a small basis of assignments $a$ (one per clause of a CNF), and each hull has a DNF of size at most $\mathrm{dnf}(f)$ after the shift. The algorithm maintains a conjunction of hulls, uses positive counterexamples to grow hulls by membership queries that walk toward minimal positive points, and negative counterexamples to add new basis assignments.

Key unstated prerequisites needed before this node is ready for formalization:

- $a$-monotone functions, monotone hulls and the monotone basis of a Boolean function.
- Size relations between DNF, CNF and decision-tree representations.

## Depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Proof depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Sources

- N. H. Bshouty, "Exact learning Boolean functions via the monotone theory", Information and Computation 123(1) (1995), 146–153, [doi:10.1006/inco.1995.1164](https://doi.org/10.1006/inco.1995.1164) (main theorem, stated in the abstract and introduction).
