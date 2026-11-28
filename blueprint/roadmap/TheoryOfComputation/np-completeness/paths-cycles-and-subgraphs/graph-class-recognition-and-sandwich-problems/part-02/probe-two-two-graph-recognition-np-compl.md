# PROBE (2,2)-GRAPH RECOGNITION is NP-complete

PROBE (2,2)-GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Dantas, Faria, de Figueiredo and Teixeira (2016; announced 2013).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PROBE (2,2)-GRAPH RECOGNITION belongs to NP](probe-two-two-graph-recognition-mem-np.md), and [SAT reduces to PROBE (2,2)-GRAPH RECOGNITION](sat-dec-poly-many-one-red-probe-two-two.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PROBE (2,2)-GRAPH RECOGNITION as a decision problem](probe-two-two-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PROBE (2,2)-GRAPH RECOGNITION belongs to NP](probe-two-two-graph-recognition-mem-np.md)
- [SAT reduces to PROBE (2,2)-GRAPH RECOGNITION](sat-dec-poly-many-one-red-probe-two-two.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
