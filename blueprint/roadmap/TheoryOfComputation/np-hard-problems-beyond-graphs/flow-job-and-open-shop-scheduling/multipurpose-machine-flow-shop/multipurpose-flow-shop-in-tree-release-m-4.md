# MPM FLOW SHOP, IN-TREE, RELEASE DATES (FMPM|intree; r_i; p_ij = 1|C_max) is NP-complete

The decision problem MPM FLOW SHOP, IN-TREE, RELEASE DATES (FMPM|intree; r_i; p_ij = 1|C_max) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Brucker (2007), Chapter 10 and Table 5.3; Brucker, Garey and Johnson (1977); Brucker and
Knust, *Complexity results for scheduling problems*.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`FMPM|intree; r_i; p_ij = 1|C_max` belongs to NP](multipurpose-flow-shop-in-tree-release-m-4-2.md), and [SAT reduces to `FMPM|intree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MPM FLOW SHOP, IN-TREE, RELEASE DATES (FMPM|intree; r_i; p_ij = 1|C_max)](multipurpose-flow-shop-in-tree-release-m-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`FMPM|intree; r_i; p_ij = 1|C_max` belongs to NP](multipurpose-flow-shop-in-tree-release-m-4-2.md)
- [SAT reduces to `FMPM|intree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
