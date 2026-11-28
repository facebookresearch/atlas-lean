# PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max` is NP-complete

PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max` is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Brucker and Knust's classification (reduction from `P|outtree;p_i=1|L_max`, Brucker, Garey and Johnson 1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max` belongs to NP](out-tree-unit-parallel-batching-max-late-4-2.md), and [SAT reduces to PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max`](sat-dec-poly-many-one-red-out-tree-unit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max` as a decision problem](out-tree-unit-parallel-batching-max-late-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max` belongs to NP](out-tree-unit-parallel-batching-max-late-4-2.md)
- [SAT reduces to PARALLEL BATCHING `1|outtree;p_i=1;p-batch;b<n|L_max`](sat-dec-poly-many-one-red-out-tree-unit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
