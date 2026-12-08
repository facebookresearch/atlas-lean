# CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements is NP-complete

The decision problem [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](continuous-multiple-choice-knapsack-two.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP](continuous-multiple-choice-knapsack-two-2.md), and [SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](sat-dec-poly-many-one-red-continuous-mul.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Continuous Multiple Choice Knapsack Two Element Blocks Dec](continuous-multiple-choice-knapsack-two.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP](continuous-multiple-choice-knapsack-two-2.md)
- [SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](sat-dec-poly-many-one-red-continuous-mul.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP11] CONTINUOUS MULTIPLE CHOICE KNAPSACK, comment (p. 247): "Solvable in pseudo-polynomial time, but remains NP-complete even if `|Uᵢ| ≤ 2`, `1 ≤ i ≤ m`" (reference of the entry: [Ibaraki, 1978]; transformation from PARTITION).
- T. Ibaraki, "Approximate algorithms for the multiple-choice continuous knapsack problems", Journal of the Operations Research Society of Japan 23 (1980), 28-63, doi:10.15807/jorsj.23.28.
