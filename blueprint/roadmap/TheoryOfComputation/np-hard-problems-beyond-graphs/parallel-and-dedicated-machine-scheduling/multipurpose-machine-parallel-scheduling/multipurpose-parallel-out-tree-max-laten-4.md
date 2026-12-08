# MULTIPURPOSE-MACHINE PARALLEL SCHEDULING WITH OUT-TREE PRECEDENCE AND UNIT TIMES TO MINIMIZE MAXIMUM LATENESS is NP-complete

The decision problem MULTIPURPOSE-MACHINE PARALLEL SCHEDULING WITH OUT-TREE PRECEDENCE AND UNIT
TIMES TO MINIMIZE MAXIMUM LATENESS is NP-complete: it belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Brucker, Garey and Johnson (1977), via the case $\mu_i = \{M_1, \dots, M_m\}$; Brucker (2007), Table 5.3.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM|outtree; pᵢ = 1|L_max` belongs to NP](multipurpose-parallel-out-tree-max-laten-4-2.md), and [SAT reduces to `PMPM|outtree; pᵢ = 1|L_max`](sat-dec-poly-many-one-red-multipurpose-p-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MULTIPURPOSE-MACHINE PARALLEL SCHEDULING WITH OUT-TREE PRECEDENCE AND UNIT TIMES TO MINIMIZE MAXIMUM LATENESS](multipurpose-parallel-out-tree-max-laten-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM|outtree; pᵢ = 1|L_max` belongs to NP](multipurpose-parallel-out-tree-max-laten-4-2.md)
- [SAT reduces to `PMPM|outtree; pᵢ = 1|L_max`](sat-dec-poly-many-one-red-multipurpose-p-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
