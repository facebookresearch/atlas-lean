# QUADRATIC KNAPSACK is NP-complete

The decision problem [QUADRATIC KNAPSACK](quadratic-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC KNAPSACK belongs to NP](quadratic-knapsack-mem-np.md), and [SAT reduces to QUADRATIC KNAPSACK](sat-dec-poly-many-one-red-quadratic-knap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Knapsack Dec](quadratic-knapsack-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC KNAPSACK belongs to NP](quadratic-knapsack-mem-np.md)
- [SAT reduces to QUADRATIC KNAPSACK](sat-dec-poly-many-one-red-quadratic-knap.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Gallo, Hammer and Simeone (1980); Galli, Martello and Toth (2025).
