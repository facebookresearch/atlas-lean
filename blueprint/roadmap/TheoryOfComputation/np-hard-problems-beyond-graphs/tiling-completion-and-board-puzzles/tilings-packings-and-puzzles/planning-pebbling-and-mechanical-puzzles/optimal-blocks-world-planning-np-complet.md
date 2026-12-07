# OPTIMAL BLOCKS-WORLD PLANNING is NP-complete

The decision problem OPTIMAL BLOCKS-WORLD PLANNING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMAL BLOCKS-WORLD PLANNING belongs to NP](optimal-blocks-world-planning-mem-np.md), and [SAT reduces to OPTIMAL BLOCKS-WORLD PLANNING](sat-dec-poly-many-one-red-optimal-blocks.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Optimal Blocks World Planning Dec](optimal-blocks-world-planning-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMAL BLOCKS-WORLD PLANNING belongs to NP](optimal-blocks-world-planning-mem-np.md)
- [SAT reduces to OPTIMAL BLOCKS-WORLD PLANNING](sat-dec-poly-many-one-red-optimal-blocks.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Gupta and D. S. Nau, "On the complexity of blocks-world planning", Artificial Intelligence 56 (1992), 223-254, doi:10.1016/0004-3702(92)90028-V (Section 1: the Elementary Blocks World; Section 5: PBW PLAN, the special case with a completely specified goal state; Section 7, results 2 and 5: deciding whether there is a plan of length `L` or less is NP-complete, also when the goal state is completely specified).
