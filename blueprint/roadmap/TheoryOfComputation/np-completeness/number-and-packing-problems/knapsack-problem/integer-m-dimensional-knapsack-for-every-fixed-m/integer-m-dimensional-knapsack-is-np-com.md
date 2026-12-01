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

- Crescenzi and Kann, MAXIMUM INTEGER M-DIMENSIONAL KNAPSACK; Chandra, Hirschberg and Wong (1976); Garey and Johnson (1979), [MP10] (the case `m = 1`); Lueker (1975).
