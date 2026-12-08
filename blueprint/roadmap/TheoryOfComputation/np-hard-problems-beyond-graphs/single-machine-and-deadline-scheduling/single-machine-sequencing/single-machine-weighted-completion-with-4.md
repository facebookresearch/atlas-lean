# SINGLE-MACHINE WEIGHTED COMPLETION TIME WITH REJECTION is NP-complete

The decision problem SINGLE-MACHINE WEIGHTED COMPLETION TIME WITH REJECTION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time) belongs to NP](part-02/single-machine-weighted-completion-with-4-2.md), and [SAT reduces to SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time)](part-02/sat-dec-poly-many-one-red-single-machine-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE WEIGHTED COMPLETION TIME WITH REJECTION as a decision problem](single-machine-weighted-completion-with-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time) belongs to NP](part-02/single-machine-weighted-completion-with-4-2.md)
- [SAT reduces to SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time)](part-02/sat-dec-poly-many-one-red-single-machine-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. W. Engels, D. R. Karger, S. G. Kolliopoulos, S. Sengupta, R. N. Uma and J. Wein, "Techniques for scheduling with rejection", Journal of Algorithms 49(1) (2003), 175-191, doi:10.1016/S0196-6774(03)00078-6 (conference version: ESA 1998, LNCS 1461, 490-501, doi:10.1007/3-540-68530-8_41).
