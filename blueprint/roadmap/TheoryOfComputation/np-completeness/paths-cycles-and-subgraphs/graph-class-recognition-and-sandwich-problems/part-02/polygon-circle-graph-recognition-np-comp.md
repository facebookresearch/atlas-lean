# RECOGNITION OF POLYGON-CIRCLE GRAPHS is NP-complete

RECOGNITION OF POLYGON-CIRCLE GRAPHS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Pergel (2007).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF POLYGON-CIRCLE GRAPHS belongs to NP](polygon-circle-graph-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF POLYGON-CIRCLE GRAPHS](sat-dec-poly-many-one-red-polygon-circle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RECOGNITION OF POLYGON-CIRCLE GRAPHS as a decision problem](polygon-circle-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF POLYGON-CIRCLE GRAPHS belongs to NP](polygon-circle-graph-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF POLYGON-CIRCLE GRAPHS](sat-dec-poly-many-one-red-polygon-circle.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
