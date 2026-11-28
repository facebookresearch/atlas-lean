# ROUTING TREE CONGESTION is NP-complete

ROUTING TREE CONGESTION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Seymour and Thomas (1994); Crescenzi and Kann, MINIMUM ROUTING TREE CONGESTION.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROUTING TREE CONGESTION belongs to NP](routing-tree-congestion-mem-np.md), and [SAT reduces to ROUTING TREE CONGESTION](sat-dec-poly-many-one-red-routing-tree-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROUTING TREE CONGESTION as a decision problem](routing-tree-congestion-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROUTING TREE CONGESTION belongs to NP](routing-tree-congestion-mem-np.md)
- [SAT reduces to ROUTING TREE CONGESTION](sat-dec-poly-many-one-red-routing-tree-c.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
