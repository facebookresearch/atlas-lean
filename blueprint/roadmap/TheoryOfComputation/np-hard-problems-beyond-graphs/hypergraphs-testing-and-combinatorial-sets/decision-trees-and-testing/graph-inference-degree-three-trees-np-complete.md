# GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 is NP-complete

The decision problem GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP](graph-inference-degree-three-trees-mem-n.md), and [SAT reduces to GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3](sat-dec-poly-many-one-red-graph-inferenc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 as a decision problem](graph-inference-degree-three-trees-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP](graph-inference-degree-three-trees-mem-n.md)
- [SAT reduces to GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3](sat-dec-poly-many-one-red-graph-inferenc.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- O. Maruyama and S. Miyano, "Graph inference from a walk for trees of bounded degree 3 is NP-complete", in *Mathematical Foundations of Computer Science 1995*, Lecture Notes in Computer Science 969, Springer (1995), 257-266, doi:10.1007/3-540-60246-1_132 (Theorem 1; full version: RIFIS Technical Report 94, Kyushu University (1994), https://hdl.handle.net/2324/3076).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM GRAPH INFERENCE.
