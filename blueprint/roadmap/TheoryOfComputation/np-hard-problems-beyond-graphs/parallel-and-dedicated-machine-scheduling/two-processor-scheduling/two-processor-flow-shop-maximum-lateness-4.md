# TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS is NP-complete

The decision problem TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP](two-processor-flow-shop-maximum-lateness-4-2.md), and [SAT reduces to TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS](sat-dec-poly-many-one-red-two-processor-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS as a decision problem](two-processor-flow-shop-maximum-lateness-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP](two-processor-flow-shop-maximum-lateness-4-2.md)
- [SAT reduces to TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS](sat-dec-poly-many-one-red-two-processor-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 1(k) and Theorem 4(c) in the preprint, Mathematisch Centrum report BW 43/75 (1975), https://ir.cwi.nl/pub/9725 (KNAPSACK reduces to `n|1|r_n ≥ 0|Lmax`, which reduces to `n|2|F|Lmax`: `F2||Lmax`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Flow-shop problems without preemption" (`F2||Lmax`, minimal NP-hard, credited to Lenstra, Rinnooy Kan, and Brucker 1977).
