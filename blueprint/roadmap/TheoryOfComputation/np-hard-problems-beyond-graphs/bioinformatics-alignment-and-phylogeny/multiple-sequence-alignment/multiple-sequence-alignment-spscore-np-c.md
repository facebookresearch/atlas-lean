# MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) is NP-complete

The decision problem MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Elias (2006).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) belongs to NP](multiple-sequence-alignment-spscore-mem.md), and [SAT reduces to MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet)](sat-dec-poly-many-one-red-multiple-seque.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet)](multiple-sequence-alignment-spscore-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) belongs to NP](multiple-sequence-alignment-spscore-mem.md)
- [SAT reduces to MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet)](sat-dec-poly-many-one-red-multiple-seque.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
