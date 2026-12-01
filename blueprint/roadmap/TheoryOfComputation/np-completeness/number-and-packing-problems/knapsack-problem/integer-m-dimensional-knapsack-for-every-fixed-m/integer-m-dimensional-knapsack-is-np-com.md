# INTEGER M-DIMENSIONAL KNAPSACK is NP-complete for every fixed `m ≥ 1`

For every `m : ℕ` with `0 < m`, the decision problem [INTEGER M-DIMENSIONAL KNAPSACK](integer-mdimensional-knapsack-dec.md) at `m` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER M-DIMENSIONAL KNAPSACK belongs to NP for every fixed `m ≥ 1`](integer-mdimensional-knapsack-mem-np.md), and [SAT reduces to INTEGER M-DIMENSIONAL KNAPSACK for every fixed `m ≥ 1`](sat-dec-poly-many-one-red-integer-mdimen.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer MDimensional Knapsack Dec](integer-mdimensional-knapsack-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER M-DIMENSIONAL KNAPSACK belongs to NP for every fixed `m ≥ 1`](integer-mdimensional-knapsack-mem-np.md)
- [SAT reduces to INTEGER M-DIMENSIONAL KNAPSACK for every fixed `m ≥ 1`](sat-dec-poly-many-one-red-integer-mdimen.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM INTEGER M-DIMENSIONAL KNAPSACK (decision version; "generalization of [MP10]").
- A. K. Chandra, D. S. Hirschberg and C. K. Wong, "Approximate algorithms for some generalized knapsack problems", Theoret. Comput. Sci. 3 (1976), 293-304, doi:10.1016/0304-3975(76)90048-7 (the multi-dimensional knapsack problem).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP10] INTEGER KNAPSACK (p. 247; reference of the entry: G. S. Lueker, "Two NP-complete problems in nonnegative integer programming", Report 178, Computer Science Laboratory, Princeton University (1975)).
