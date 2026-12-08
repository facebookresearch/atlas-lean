# TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i` belongs to NP](unit-flow-shop-chains-weighted-completio-3-2.md), and [SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i`](sat-dec-poly-many-one-red-unit-flow-shop-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME as a decision problem](unit-flow-shop-chains-weighted-completio-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i` belongs to NP](unit-flow-shop-chains-weighted-completio-3-2.md)
- [SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i`](sat-dec-poly-many-one-red-unit-flow-shop-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*, Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994), doi:10.1007/978-94-011-1192-8.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `f_nop` (flow-shop problems without preemption), Universität Osnabrück (last update 2006).
