# CLASS-CONSTRAINED KNAPSACK is NP-complete

The decision problem [CLASS-CONSTRAINED KNAPSACK](class-constrained-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLASS-CONSTRAINED KNAPSACK belongs to NP](class-constrained-knapsack-mem-np.md), and [SAT reduces to CLASS-CONSTRAINED KNAPSACK](sat-dec-poly-many-one-red-class-constrai.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Class Constrained Knapsack Dec](class-constrained-knapsack-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLASS-CONSTRAINED KNAPSACK belongs to NP](class-constrained-knapsack-mem-np.md)
- [SAT reduces to CLASS-CONSTRAINED KNAPSACK](sat-dec-poly-many-one-red-class-constrai.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM CLASS-CONSTRAINED KNAPSACK.
- H. Shachnai and T. Tamir, "On two class-constrained versions of the multiple knapsack problem", Algorithmica 29 (2001), 442-467, doi:10.1007/s004530010057 (the class-constrained multiple knapsack problem, CMKP, is NP-hard).
