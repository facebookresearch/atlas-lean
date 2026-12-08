# MATCHING CUT is NP-complete

The decision problem MATCHING CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATCHING CUT belongs to NP](matching-cut-mem-np.md), and [SAT reduces to MATCHING CUT](sat-dec-poly-many-one-red-matching-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MATCHING CUT as a decision problem](matching-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATCHING CUT belongs to NP](matching-cut-mem-np.md)
- [SAT reduces to MATCHING CUT](sat-dec-poly-many-one-red-matching-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Chvátal, "Recognizing decomposable graphs", Journal of Graph Theory 8(1) (1984), 51-53, doi:10.1002/jgt.3190080106 (recognizing decomposable graphs is NP-complete, already for graphs of maximum degree 4).
