# MPT FLOW SHOP, TREE PRECEDENCE, RELEASE DATES (FMPT|tree; r_i; p_ij = 1|C_max) is NP-complete

The decision problem MPT FLOW SHOP, TREE PRECEDENCE, RELEASE DATES (FMPT|tree; r_i; p_ij =
1|C_max) is NP-complete: it belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Brucker and Knust (1999); Brucker and Knust, *Complexity results for scheduling
problems*; Brucker (2004), Chapter 11.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`FMPT|tree; r_i; p_ij = 1|C_max` belongs to NP](multiprocessor-task-flow-shop-tree-relea-4-2.md), and [SAT reduces to `FMPT|tree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MPT FLOW SHOP, TREE PRECEDENCE, RELEASE DATES (FMPT|tree; r_i; p_ij = 1|C_max)](multiprocessor-task-flow-shop-tree-relea-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`FMPT|tree; r_i; p_ij = 1|C_max` belongs to NP](multiprocessor-task-flow-shop-tree-relea-4-2.md)
- [SAT reduces to `FMPT|tree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
