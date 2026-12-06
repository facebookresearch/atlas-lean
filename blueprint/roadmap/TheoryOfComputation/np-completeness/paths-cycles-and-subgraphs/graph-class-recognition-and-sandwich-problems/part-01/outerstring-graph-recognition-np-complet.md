# OUTERSTRING GRAPH RECOGNITION is NP-complete

OUTERSTRING GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Rok and Walczak (2019), Section 1, recording Kratochvíl (1991) and Schaefer, Sedgwick and Štefankovič (2003); ISGCI, class `gc_951`.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OUTERSTRING GRAPH RECOGNITION belongs to NP](../part-04/outerstring-graph-recognition-mem-np.md), and [SAT reduces to OUTERSTRING GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-outerstring-gr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OUTERSTRING GRAPH RECOGNITION as a decision problem](outerstring-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OUTERSTRING GRAPH RECOGNITION belongs to NP](../part-04/outerstring-graph-recognition-mem-np.md)
- [SAT reduces to OUTERSTRING GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-outerstring-gr.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
