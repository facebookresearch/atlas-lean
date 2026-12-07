# ISOMORPHIC SPANNING TREE is NP-complete

The decision problem ISOMORPHIC SPANNING TREE is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND8]; Papadimitriou and Yannakakis (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ISOMORPHIC SPANNING TREE belongs to NP](isomorphic-spanning-tree-mem-np.md), and [SAT reduces to ISOMORPHIC SPANNING TREE](sat-dec-poly-many-one-red-isomorphic-spa-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem ISOMORPHIC SPANNING TREE](isomorphic-spanning-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ISOMORPHIC SPANNING TREE belongs to NP](isomorphic-spanning-tree-mem-np.md)
- [SAT reduces to ISOMORPHIC SPANNING TREE](sat-dec-poly-many-one-red-isomorphic-spa-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
