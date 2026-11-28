# `P|intree; r_i; p_i = 1|C_max` is NP-complete

`P|intree; r_i; p_i = 1|C_max` is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Brucker, Garey and Johnson (1977); Brucker and Knust, *Complexity results for scheduling problems*.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`P|intree; r_i; p_i = 1|C_max` belongs to NP](parallel-machines-in-tree-release-makesp-4-2.md), and [SAT reduces to `P|intree; r_i; p_i = 1|C_max`](sat-dec-poly-many-one-red-parallel-machi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARALLEL MACHINES WITH IN-TREE AND RELEASE DATES (P|intree; r_i; p_i = 1|C_max) as a decision problem](parallel-machines-in-tree-release-makesp-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`P|intree; r_i; p_i = 1|C_max` belongs to NP](parallel-machines-in-tree-release-makesp-4-2.md)
- [SAT reduces to `P|intree; r_i; p_i = 1|C_max`](sat-dec-poly-many-one-red-parallel-machi.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
