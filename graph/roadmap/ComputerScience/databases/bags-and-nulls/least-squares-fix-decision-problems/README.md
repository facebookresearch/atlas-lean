# Least-squares fixes under aggregation constraints

When both the database and its integrity constraints are input, no algorithm decides whether a database with integer fixable attributes and rigid keys has a least-squares fix under extended linear denials and complex, filtering, multi-attribute, single-relation aggregation constraints. Bertossi, Bravo, Franconi and Lopatenko also establish undecidability of consistent query answering under skeptical and majority semantics.

## Idea

A sum of products can express an equation between monomials. The authors’ reduction uses denials to make occurrences of the same variable agree. The aggregation constraint tests the equation, and the existence of any fix suffices for the existence of a distance-minimizing fix. The two query results instead use fixed Boolean queries, one always false and one always true on the given schema.

The starting problem is [Hilbert’s tenth problem over the integers](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md). For its arithmetic background, the [halting set of a multi-stack machine is recursively enumerable](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/re-pred-tm2-halts-on.md), and [one such set is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md). The [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md) gives a polynomial representation over the natural numbers. Koenigsmann explains the passage to integer unknowns using [Lagrange’s four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md).

The fixed-constraint results in the DBPL paper are different. Without aggregation, Theorem 2 gives NP membership for fixed linear denials and NP-completeness for a fixed choice of denials when the question includes a positive integer bound on the square distance. Theorem 3 gives NP-completeness of fix existence and coNP-hardness of skeptical and majority query answering in data complexity for extended linear denials. The constraints witnessing hardness are fixed; these are not claims of hardness for every choice of constraints.

## Statements

- [Undecidability of least-squares fix existence](fix-existence.md)
- [The aggregation language in the undecidability theorem](aggregation-language.md)
- [The reduction from integer Diophantine solvability](diophantine-reduction.md)
- [Finitely many instances within the distance of a fix](bounded-instances.md)
- [A fix implies the existence of a least-squares fix](minimum-fix.md)
- [Cardinality of a closed integer interval](integer-interval-cardinality.md), bounding the choices for one entry.
- [A finite dependent product of finite sets is finite](finite-dependent-product.md), combining the choices for all entries.
- [A function on a nonempty finite set attains a minimum](finite-minimum.md), applied to square distance.
- [The skeptical ground-query reduction](skeptical-reduction.md)
- [The majority ground-query reduction](majority-reduction.md)
- [Undecidability of skeptical consistent query answering](skeptical-cqa.md)
- [Undecidability of majority consistent query answering](majority-cqa.md)

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [*Complexity and Approximation of Fixing Numerical Attributes in Databases Under Integrity Constraints*](https://doi.org/10.1007/11601524_17), DBPL 2005, LNCS 3774, pp. 262–278: §§2–4, Propositions 1–2 and Theorems 1–3, especially pp. 268–269. [Extended version](https://arxiv.org/abs/cs/0503032v3), Appendices A.1–A.2.
- J. Koenigsmann, [*Undecidability in number theory*](https://doi.org/10.1007/978-3-642-54936-6_5), in *Model Theory in Algebra, Analysis and Arithmetic*, 2014; [arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1), §§3.2–3.3, Corollary 3.7 and the paragraph following its proof.
