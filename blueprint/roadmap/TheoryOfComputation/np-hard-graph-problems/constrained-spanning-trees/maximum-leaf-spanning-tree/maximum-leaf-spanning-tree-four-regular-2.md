# MAXIMUM LEAF SPANNING TREE on 4-regular graphs is NP-complete

The decision problem MAXIMUM LEAF SPANNING TREE on 4-regular graphs is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND2]; Reich (2016).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP](maximum-leaf-spanning-tree-four-regular-2-2.md), and [SAT reduces to MAXIMUM LEAF SPANNING TREE on 4-regular graphs](sat-dec-poly-many-one-red-maximum-leaf-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM LEAF SPANNING TREE on 4-regular graphs](maximum-leaf-spanning-tree-four-regular.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP](maximum-leaf-spanning-tree-four-regular-2-2.md)
- [SAT reduces to MAXIMUM LEAF SPANNING TREE on 4-regular graphs](sat-dec-poly-many-one-red-maximum-leaf-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
