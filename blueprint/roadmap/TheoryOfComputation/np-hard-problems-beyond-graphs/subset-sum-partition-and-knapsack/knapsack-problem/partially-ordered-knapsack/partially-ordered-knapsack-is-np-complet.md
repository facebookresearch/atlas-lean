# PARTIALLY ORDERED KNAPSACK is NP-complete

The decision problem [PARTIALLY ORDERED KNAPSACK](partially-ordered-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIALLY ORDERED KNAPSACK belongs to NP](partially-ordered-knapsack-mem-np.md), and [SAT reduces to PARTIALLY ORDERED KNAPSACK](sat-dec-poly-many-one-red-partially-orde.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partially Ordered Knapsack Dec](partially-ordered-knapsack-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIALLY ORDERED KNAPSACK belongs to NP](partially-ordered-knapsack-mem-np.md)
- [SAT reduces to PARTIALLY ORDERED KNAPSACK](sat-dec-poly-many-one-red-partially-orde.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP12] PARTIALLY ORDERED KNAPSACK.
- D. S. Johnson and K. A. Niemi, "On knapsacks, partitions, and a new dynamic programming technique for trees", Mathematics of Operations Research 8 (1983), 1-14, doi:10.1287/moor.8.1.1.
