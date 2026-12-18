# Approximate fingerprints: limits of learning from equivalence queries

Angluin's approximate fingerprints method shows that many natural classes, such as DFAs and DNF formulas, cannot be exactly learned in polynomial time from equivalence queries alone, even with arbitrary polynomial-size hypotheses from a given class.

**Theorem (Angluin, 1990).** Let $C$ and $H$ be classes of representations of subsets of a domain $X$, each with a size measure. $C$ has approximate fingerprints with respect to $H$ if for every polynomial $q$ there are infinitely many $n$ and nonempty finite sets $T_n \subseteq C$ of targets, each of size at most $n$, such that for every hypothesis $h \in H$ of size at most $q(n)$ there is a point $x_h \in X$ on which fewer than $|T_n|/q(n)$ of the targets in $T_n$ agree with $h$. If $C$ has approximate fingerprints with respect to $H$, then no deterministic algorithm exactly identifies every target in $C$ using equivalence queries with hypotheses from $H$ in time polynomial in the target size $n$ (the time bound also bounding the sizes of the queried hypotheses). DFAs, nondeterministic finite automata, context-free grammars and DNF formulas have approximate fingerprints with respect to themselves.

## Expansion

Suppose an algorithm $A$ runs in time $p(n)$; choose a polynomial $q$ with $q(n) > p(n) + 1$ for all large $n$, and take $n$ and $T_n$ as in the definition. Simulate $A$ with an adversary that answers each equivalence query $h$ (of size at most $p(n) \le q(n)$) with the counterexample $x_h$, labeled with the label opposite to $h$'s. Each answer is consistent with every target in $T_n$ that disagrees with $h$ on $x_h$, and eliminates the fewer than $|T_n|/q(n)$ targets agreeing with $h$ there. After at most $p(n)$ queries the total number of eliminated targets is less than $p(n)|T_n|/q(n) < |T_n| - |T_n|/q(n)$, so at least two targets remain consistent with all answers (an extra margin handles the final output), and $A$ must fail on one of them.

Key unstated prerequisites needed before this node is ready for formalization:

- Exact learning from equivalence queries and adversary arguments.
- Approximate fingerprints and counting of eliminated targets across the whole run.
- Constructions of approximate fingerprints for automata and DNF formulas.

## Depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Proof depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)
- [Minimally adequate teacher and observation tables](minimally-adequate-teacher-and-observation-tables.md)

## Sources

- D. Angluin, "Negative results for equivalence queries", Machine Learning 5(2) (1990), 121–150, [doi:10.1023/A:1022692615781](https://doi.org/10.1023/A:1022692615781) (approximate fingerprints theorem and its applications to automata, grammars and DNF).
