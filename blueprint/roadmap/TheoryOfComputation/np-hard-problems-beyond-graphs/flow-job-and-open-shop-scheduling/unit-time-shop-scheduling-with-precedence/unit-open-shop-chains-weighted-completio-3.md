# TWO-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i` belongs to NP](unit-open-shop-chains-weighted-completio-3-2.md), and [SAT reduces to OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i`](sat-dec-poly-many-one-red-unit-open-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME as a decision problem](unit-open-shop-chains-weighted-completio-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i` belongs to NP](unit-open-shop-chains-weighted-completio-3-2.md)
- [SAT reduces to OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i`](sat-dec-poly-many-one-red-unit-open-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149 (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `o_nop` (open-shop problems without preemption), Universität Osnabrück (last update 2006).
