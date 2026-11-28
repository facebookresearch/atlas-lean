# UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression is NP-complete

The decision problem [UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression](unification-with-commutative-operators-s.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression belongs to NP](unification-with-commutative-operators-s-2.md), and [SAT reduces to UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression](sat-dec-poly-many-one-red-unification-wi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unification With Commutative Operators Short Dec](unification-with-commutative-operators-s.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression belongs to NP](unification-with-commutative-operators-s-2.md)
- [SAT reduces to UNIFICATION WITH COMMUTATIVE OPERATORS with at most 7 occurrences of constants and variables per expression](sat-dec-poly-many-one-red-unification-wi.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN16], comment.
