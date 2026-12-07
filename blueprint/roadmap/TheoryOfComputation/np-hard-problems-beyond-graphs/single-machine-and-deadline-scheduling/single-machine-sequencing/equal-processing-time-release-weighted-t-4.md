# SINGLE-MACHINE EQUAL PROCESSING TIMES WITH RELEASE DATES, WEIGHTED TARDINESS is NP-complete

The decision problem SINGLE-MACHINE EQUAL PROCESSING TIMES WITH RELEASE DATES, WEIGHTED TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`) belongs to NP](part-01/equal-processing-time-release-weighted-t-3-2.md), and [SAT reduces to EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`)](part-01/sat-dec-poly-many-one-red-equal-processi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE EQUAL PROCESSING TIMES WITH RELEASE DATES, WEIGHTED TARDINESS as a decision problem](equal-processing-time-release-weighted-t-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`) belongs to NP](part-01/equal-processing-time-release-weighted-t-3-2.md)
- [SAT reduces to EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`)](part-01/sat-dec-poly-many-one-red-equal-processi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Z.-L. Chen and N. G. Hall, "Strong NP-hardness and approximation algorithm for weighted tardiness with release dates and identical processing times", arXiv:2609.28751 (2026), Section 3 and Theorem 1 (preprint).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `ein_ma` (single machine problems), entry `1|p_i=p;r_i|Σw_iT_i` (listed as open).
