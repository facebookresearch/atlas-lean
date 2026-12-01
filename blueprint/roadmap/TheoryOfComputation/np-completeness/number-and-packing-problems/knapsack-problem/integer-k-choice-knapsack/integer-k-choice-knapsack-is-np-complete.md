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

- Crescenzi and Kann, MAXIMUM INTEGER K-CHOICE KNAPSACK; Chandra, Hirschberg and Wong (1976); Garey and Johnson (1979), [MP10] (the case `k = 1`); Lueker (1975).
