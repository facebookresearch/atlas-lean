# Exact learning of propositional Horn formulas

Angluin, Frazier and Pitt showed that Horn formulas are exactly learnable in polynomial time from membership and equivalence queries, while neither type of query alone suffices.

**Theorem (Angluin–Frazier–Pitt, 1992).** A Horn clause over $x_1, \ldots, x_n$ is a disjunction of literals with at most one positive literal, written $A \Rightarrow x_i$ (for a set $A$ of variables and a variable $x_i$) or $A \Rightarrow \bot$ (no positive literal); a Horn formula is a conjunction of Horn clauses, and the empty conjunction is the constant true. There is a deterministic algorithm that, given $n$ and access to a membership oracle and an equivalence oracle for an unknown Boolean function $f : \{0,1\}^n \to \{0,1\}$ expressible as a Horn formula with $m$ clauses, outputs a Horn formula equivalent to $f$, asking equivalence queries only with Horn formulas, using a number of queries and time polynomial in $n$ and $m$ (specifically $O(m^2 n)$ equivalence and $O(m^2 n^2)$ membership queries). Moreover, there is no polynomial-time algorithm exactly learning Horn formulas from equivalence queries alone with Horn hypotheses, and none from membership queries alone.

## Expansion

The algorithm maintains a list of negative examples $s_1, \ldots, s_k$ (assignments where $f = 0$). The hypothesis is the conjunction, over $j$, of all clauses $A_j \Rightarrow b$ where $A_j$ is the set of variables true in $s_j$ and $b$ ranges over the variables false in $s_j$ together with $\bot$; every such clause is satisfied by the positive assignments known so far, and clauses violated by positive counterexamples are removed. A negative counterexample $x$ is intersected (bitwise AND) with the first $s_j$ such that $x \wedge s_j$ is negative (checked by a membership query) and has fewer true variables than $s_j$; it replaces $s_j$, or is appended if no such $j$ exists. Each $s_j$ can be shown to violate a distinct clause of a fixed minimal Horn formula for $f$, which bounds the list length by $m$ and the refinements by $n$ per entry. The lower bounds are separate constructions: approximate fingerprints for equivalence queries alone, and an adversary argument for membership queries alone.

Key unstated prerequisites needed before this node is ready for formalization:

- Horn clauses including purely negative clauses $A \Rightarrow \bot$.
- Intersection-closure of the set of models of a Horn formula.
- The invariant linking the stored negative examples to distinct target clauses.

## Depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Proof depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)
- [Approximate fingerprints: limits of learning from equivalence queries](approximate-fingerprints-equivalence-queries.md)

## Sources

- D. Angluin, M. Frazier and L. Pitt, "Learning conjunctions of Horn clauses", Machine Learning 9(2–3) (1992), 147–164, [doi:10.1023/A:1022689015665](https://doi.org/10.1023/A:1022689015665) (main learning algorithm and the two lower bounds).
