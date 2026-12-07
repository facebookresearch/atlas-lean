# TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME is NP-complete

The decision problem TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i` belongs to NP](two-processor-open-shop-mean-flow-time-m.md), and [SAT reduces to TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i`](sat-dec-poly-many-one-red-two-processor-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME as a decision problem](two-processor-open-shop-mean-flow-time-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i` belongs to NP](two-processor-open-shop-mean-flow-time-m.md)
- [SAT reduces to TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i`](sat-dec-poly-many-one-red-two-processor-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. O. Achugbue and F. Y. Chin, "Scheduling the open shop to minimize mean flow time", SIAM Journal on Computing 11 (1982), 709-720, doi:10.1137/0211058.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `o_nop` (open-shop problems without preemption), Universität Osnabrück (last update 2006).
