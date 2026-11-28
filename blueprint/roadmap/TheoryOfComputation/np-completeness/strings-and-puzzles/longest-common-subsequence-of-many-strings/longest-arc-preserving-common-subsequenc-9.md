# LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing) is NP-complete

The decision problem [LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing)](longest-arc-preserving-common-subsequenc-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing) belongs to NP](longest-arc-preserving-common-subsequenc-4.md), and [SAT reduces to LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing)](sat-dec-poly-many-one-red-longest-arc-pr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Longest Arc Preserving Common Subsequence Crossing Dec](longest-arc-preserving-common-subsequenc-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing) belongs to NP](longest-arc-preserving-common-subsequenc-4.md)
- [SAT reduces to LONGEST ARC-PRESERVING COMMON SUBSEQUENCE (crossing, crossing)](sat-dec-poly-many-one-red-longest-arc-pr.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Evans (1999); Lin, Chen, Jiang and Wen (2002).
