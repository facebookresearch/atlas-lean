# ISOMORPHIC SPANNING TREE for full binary trees is NP-complete

The decision problem ISOMORPHIC SPANNING TREE for full binary trees is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND8], comment (b); Papadimitriou and Yannakakis (1978;
published 1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ISOMORPHIC SPANNING TREE belongs to NP for full binary trees](isomorphic-spanning-tree-full-binary-mem.md), and [SAT reduces to ISOMORPHIC SPANNING TREE for full binary trees](sat-dec-poly-many-one-red-isomorphic-spa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem ISOMORPHIC SPANNING TREE for full binary trees](isomorphic-spanning-tree-full-binary-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ISOMORPHIC SPANNING TREE belongs to NP for full binary trees](isomorphic-spanning-tree-full-binary-mem.md)
- [SAT reduces to ISOMORPHIC SPANNING TREE for full binary trees](sat-dec-poly-many-one-red-isomorphic-spa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
