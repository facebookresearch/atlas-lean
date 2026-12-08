# TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP](o2-unit-chains-no-wait-weighted-completi-3-2.md), and [SAT reduces to NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i`](sat-dec-poly-many-one-red-o2-unit-chains.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME as a decision problem](o2-unit-chains-no-wait-weighted-completi-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP](o2-unit-chains-no-wait-weighted-completi-3-2.md)
- [SAT reduces to NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i`](sat-dec-poly-many-one-red-o2-unit-chains.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1; recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with nowait" (University of Osnabrück, http://www2.informatik.uni-osnabrueck.de/knust/class/), problem `O2|p_ij=1;chains;no-wait|Σw_iC_i`, credited to Timkovsky (2003).
