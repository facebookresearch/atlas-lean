# P_4-BIPARTITE GRAPH RECOGNITION is NP-complete

P_4-BIPARTITE GRAPH RECOGNITION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Hoàng and Le (2001), Lemma 1; Achlioptas (1997).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [P_4-BIPARTITE GRAPH RECOGNITION belongs to NP](../part-04/p4-bipartite-recognition-mem-np.md), and [SAT reduces to P_4-BIPARTITE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-p4-bipartite-r.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [P_4-BIPARTITE GRAPH RECOGNITION as a decision problem](p4-bipartite-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [P_4-BIPARTITE GRAPH RECOGNITION belongs to NP](../part-04/p4-bipartite-recognition-mem-np.md)
- [SAT reduces to P_4-BIPARTITE GRAPH RECOGNITION](../part-04/sat-dec-poly-many-one-red-p4-bipartite-r.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
