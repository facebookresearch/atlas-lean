# FIXED-START SCHEDULING ON TWO MACHINE TYPES, MACHINE COST is NP-complete

The decision problem FIXED-START SCHEDULING ON TWO MACHINE TYPES, MACHINE COST belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times) belongs to NP](fixed-start-two-machine-types-cost-mem-n.md), and [SAT reduces to SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times)](sat-dec-poly-many-one-red-fixed-start-tw.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FIXED-START SCHEDULING ON TWO MACHINE TYPES, MACHINE COST as a decision problem](fixed-start-two-machine-types-cost-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times) belongs to NP](fixed-start-two-machine-types-cost-mem-n.md)
- [SAT reduces to SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times)](sat-dec-poly-many-one-red-fixed-start-tw.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. Nakajima, S. L. Hakimi and J. K. Lenstra, "Complexity results for scheduling tasks in fixed intervals on two types of machines", SIAM Journal on Computing 11 (1982), 512-520, doi:10.1137/0211040, Theorem 2 ("The FST problem is NP-hard in the strong sense").
