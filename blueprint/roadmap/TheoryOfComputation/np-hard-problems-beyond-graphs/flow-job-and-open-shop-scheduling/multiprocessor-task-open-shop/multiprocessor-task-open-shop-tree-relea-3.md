# MPT OPEN SHOP, TREE PRECEDENCE, RELEASE DATES (OMPT|tree; r_i; p_ij = 1|C_max) is NP-complete

The decision problem MPT OPEN SHOP, TREE PRECEDENCE, RELEASE DATES (OMPT|tree; r_i; p_ij =
1|C_max) is NP-complete: it belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Timkovsky (2003); Brucker and Knust, *Complexity results for scheduling problems*;
Brucker (2004), Chapter 11.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT|tree; r_i; p_ij = 1|C_max` belongs to NP](multiprocessor-task-open-shop-tree-relea-3-2.md), and [SAT reduces to `OMPT|tree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MPT OPEN SHOP, TREE PRECEDENCE, RELEASE DATES (OMPT|tree; r_i; p_ij = 1|C_max)](multiprocessor-task-open-shop-tree-relea-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT|tree; r_i; p_ij = 1|C_max` belongs to NP](multiprocessor-task-open-shop-tree-relea-3-2.md)
- [SAT reduces to `OMPT|tree; r_i; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
