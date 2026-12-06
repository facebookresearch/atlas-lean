# PERFECTLY ORDERABLE GRAPH RECOGNITION is NP-complete

PERFECTLY ORDERABLE GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Middendorf and Pfeiffer (1990).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERFECTLY ORDERABLE GRAPH RECOGNITION belongs to NP](../part-04/perfectly-orderable-graph-mem-np.md), and [SAT reduces to PERFECTLY ORDERABLE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-perfectly-orde.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PERFECTLY ORDERABLE GRAPH RECOGNITION as a decision problem](perfectly-orderable-graph-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERFECTLY ORDERABLE GRAPH RECOGNITION belongs to NP](../part-04/perfectly-orderable-graph-mem-np.md)
- [SAT reduces to PERFECTLY ORDERABLE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-perfectly-orde.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
