# SINGLE-MACHINE SCHEDULING WITH CHAINS AND A TIME LAG, MAKESPAN is NP-complete

The decision problem SINGLE-MACHINE SCHEDULING WITH CHAINS AND A TIME LAG, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`1|chains(l)|Cmax` belongs to NP](part-02/single-machine-chains-time-lag-makespan-4-2.md), and [SAT reduces to `1|chains(l)|Cmax`](part-02/sat-dec-poly-many-one-red-single-machine.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE SCHEDULING WITH CHAINS AND A TIME LAG, MAKESPAN as a decision problem](single-machine-chains-time-lag-makespan-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`1|chains(l)|Cmax` belongs to NP](part-02/single-machine-chains-time-lag-makespan-4-2.md)
- [SAT reduces to `1|chains(l)|Cmax`](part-02/sat-dec-poly-many-one-red-single-machine.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Wikum, D. C. Llewellyn, and G. L. Nemhauser, "One-machine generalized precedence constrained scheduling problems", Operations Research Letters 16(2) (1994), 87-99, doi:10.1016/0167-6377(94)90064-7; recorded as strongly NP-hard in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Single machine problems with non-negative time-lags" (University of Osnabrück), minimal NP-hard problem `1|chains(l)|Cmax`.
