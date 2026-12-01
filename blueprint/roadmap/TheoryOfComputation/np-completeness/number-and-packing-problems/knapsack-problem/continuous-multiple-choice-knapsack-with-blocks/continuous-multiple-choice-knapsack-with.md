# CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements is NP-complete

The decision problem [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](continuous-multiple-choice-knapsack-two.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP](continuous-multiple-choice-knapsack-two-2.md), and [SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](sat-dec-poly-many-one-red-continuous-mul.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Continuous Multiple Choice Knapsack Two Element Blocks Dec](continuous-multiple-choice-knapsack-two.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements belongs to NP](continuous-multiple-choice-knapsack-two-2.md)
- [SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK with blocks of at most two elements](sat-dec-poly-many-one-red-continuous-mul.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP11], comment; Ibaraki (1980).
