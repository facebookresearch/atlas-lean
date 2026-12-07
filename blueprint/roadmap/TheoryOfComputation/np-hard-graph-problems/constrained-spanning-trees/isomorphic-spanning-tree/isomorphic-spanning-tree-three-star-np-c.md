# ISOMORPHIC SPANNING TREE for 3-stars is NP-complete

The decision problem ISOMORPHIC SPANNING TREE for 3-stars is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND8], comment (c) (Garey and Johnson, unpublished).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ISOMORPHIC SPANNING TREE belongs to NP for 3-stars](isomorphic-spanning-tree-three-star-mem.md), and [SAT reduces to ISOMORPHIC SPANNING TREE for 3-stars](sat-dec-poly-many-one-red-isomorphic-spa-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem ISOMORPHIC SPANNING TREE for 3-stars](isomorphic-spanning-tree-three-star-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ISOMORPHIC SPANNING TREE belongs to NP for 3-stars](isomorphic-spanning-tree-three-star-mem.md)
- [SAT reduces to ISOMORPHIC SPANNING TREE for 3-stars](sat-dec-poly-many-one-red-isomorphic-spa-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
