# KAKURO (CROSS SUM) is NP-complete

The decision problem [KAKURO (CROSS SUM)](kakuro-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KAKURO (CROSS SUM) belongs to NP](kakuro-mem-np.md), and [SAT reduces to KAKURO (CROSS SUM)](sat-dec-poly-many-one-red-kakuro.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Kakuro Dec](kakuro-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KAKURO (CROSS SUM) belongs to NP](kakuro-mem-np.md)
- [SAT reduces to KAKURO (CROSS SUM)](sat-dec-poly-many-one-red-kakuro.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Seta (2002), Section 2.1; Yato and Seta (2003).
