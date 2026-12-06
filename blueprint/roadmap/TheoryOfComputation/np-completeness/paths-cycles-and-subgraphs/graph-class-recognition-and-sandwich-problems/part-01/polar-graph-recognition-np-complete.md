# POLAR GRAPH RECOGNITION is NP-complete

POLAR GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Chernyak and Chernyak (1986); Le and Nevries (2014).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POLAR GRAPH RECOGNITION belongs to NP](../part-04/polar-graph-recognition-mem-np.md), and [SAT reduces to POLAR GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-polar-graph-re.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POLAR GRAPH RECOGNITION as a decision problem](polar-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POLAR GRAPH RECOGNITION belongs to NP](../part-04/polar-graph-recognition-mem-np.md)
- [SAT reduces to POLAR GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-polar-graph-re.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
