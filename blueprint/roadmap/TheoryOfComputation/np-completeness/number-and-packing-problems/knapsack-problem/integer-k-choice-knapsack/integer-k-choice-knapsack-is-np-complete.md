# INTEGER K-CHOICE KNAPSACK is NP-complete

The decision problem [INTEGER K-CHOICE KNAPSACK](integer-kchoice-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER K-CHOICE KNAPSACK belongs to NP](integer-kchoice-knapsack-mem-np.md), and [SAT reduces to INTEGER K-CHOICE KNAPSACK](sat-dec-poly-many-one-red-integer-kchoic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer KChoice Knapsack Dec](integer-kchoice-knapsack-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER K-CHOICE KNAPSACK belongs to NP](integer-kchoice-knapsack-mem-np.md)
- [SAT reduces to INTEGER K-CHOICE KNAPSACK](sat-dec-poly-many-one-red-integer-kchoic.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM INTEGER K-CHOICE KNAPSACK (decision version; "similar to [MP11]").
- A. K. Chandra, D. S. Hirschberg and C. K. Wong, "Approximate algorithms for some generalized knapsack problems", Theoret. Comput. Sci. 3 (1976), 293-304, doi:10.1016/0304-3975(76)90048-7 (the integer multiple-choice knapsack problem).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP10] INTEGER KNAPSACK (p. 247; reference of the entry: G. S. Lueker, "Two NP-complete problems in nonnegative integer programming", Report 178, Computer Science Laboratory, Princeton University (1975)).
