# TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2` is NP-complete:

Deciding truth-functional completeness remains NP-complete when the collection `C` consists of exactly two distinct Boolean expressions.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2` belongs to NP:](two-expressions-mem-np.md), and [SAT reduces to TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2` :](sat-dec-poly-many-one-red-two-expression.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Expressions Dec](two-expressions-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2` belongs to NP:](two-expressions-mem-np.md)
- [SAT reduces to TRUTH-FUNCTIONALLY COMPLETE CONNECTIVES with `|C| = 2` :](sat-dec-poly-many-one-red-two-expression.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
