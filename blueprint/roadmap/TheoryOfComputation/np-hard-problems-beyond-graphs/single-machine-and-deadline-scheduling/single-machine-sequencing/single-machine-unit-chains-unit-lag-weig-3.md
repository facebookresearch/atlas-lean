# SINGLE-MACHINE UNIT JOBS WITH CHAINS AND UNIT LAG, WEIGHTED COMPLETION TIME is NP-complete

The decision problem SINGLE-MACHINE UNIT JOBS WITH CHAINS AND UNIT LAG, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`1|chains(1);p_i=1|Σw_iC_i` belongs to NP](part-02/single-machine-unit-chains-unit-lag-weig-3-2.md), and [SAT reduces to `1|chains(1);p_i=1|Σw_iC_i`](part-02/sat-dec-poly-many-one-red-single-machine-2-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE UNIT JOBS WITH CHAINS AND UNIT LAG, WEIGHTED COMPLETION TIME as a decision problem](single-machine-unit-chains-unit-lag-weig-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`1|chains(1);p_i=1|Σw_iC_i` belongs to NP](part-02/single-machine-unit-chains-unit-lag-weig-3-2.md)
- [SAT reduces to `1|chains(1);p_i=1|Σw_iC_i`](part-02/sat-dec-poly-many-one-red-single-machine-2-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Single machine problems with non-negative time-lags" (University of Osnabrück, last updated 2003), minimal NP-hard problem (strong sense) `1|chains(1);p_i=1|Σw_iC_i`, citing V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*, Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994), doi:10.1007/978-94-011-1192-8.
