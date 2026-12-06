# PATH ORDERABLE GRAPH RECOGNITION is NP-complete

PATH ORDERABLE GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Corneil, Köhler, Olariu and Stewart (2006).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH ORDERABLE GRAPH RECOGNITION belongs to NP](../part-04/path-orderable-graph-recognition-mem-np.md), and [SAT reduces to PATH ORDERABLE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-path-orderable.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH ORDERABLE GRAPH RECOGNITION as a decision problem](path-orderable-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATH ORDERABLE GRAPH RECOGNITION belongs to NP](../part-04/path-orderable-graph-recognition-mem-np.md)
- [SAT reduces to PATH ORDERABLE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-path-orderable.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
