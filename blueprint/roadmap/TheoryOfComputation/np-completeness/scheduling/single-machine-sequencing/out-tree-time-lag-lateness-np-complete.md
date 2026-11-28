# `1|outtree(l); pᵢ = 1|L_max` is NP-complete

`1|outtree(l); pᵢ = 1|L_max` is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Brucker and Knust (1999); Brucker and Knust, *Complexity results for scheduling problems*.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`1|outtree(l); pᵢ = 1|L_max` belongs to NP](out-tree-time-lag-lateness-mem-np.md), and [SAT reduces to `1|outtree(l); pᵢ = 1|L_max`](sat-dec-poly-many-one-red-out-tree-time.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OUT-TREE TIME LAGS, MAXIMUM LATENESS (1|outtree(l); pᵢ = 1|L_max) as a decision problem](out-tree-time-lag-lateness-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`1|outtree(l); pᵢ = 1|L_max` belongs to NP](out-tree-time-lag-lateness-mem-np.md)
- [SAT reduces to `1|outtree(l); pᵢ = 1|L_max`](sat-dec-poly-many-one-red-out-tree-time.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
