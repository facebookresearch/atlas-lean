# INTEGER KNAPSACK with `s(u) = v(u)` is NP-complete

The decision problem [INTEGER KNAPSACK with `s(u) = v(u)`](integer-knapsack-equal-size-value-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER KNAPSACK with `s(u) = v(u)` belongs to NP](integer-knapsack-equal-size-value-mem-np.md), and [SAT reduces to INTEGER KNAPSACK with `s(u) = v(u)`](sat-dec-poly-many-one-red-integer-knapsa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer Knapsack Equal Size Value Dec](integer-knapsack-equal-size-value-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER KNAPSACK with `s(u) = v(u)` belongs to NP](integer-knapsack-equal-size-value-mem-np.md)
- [SAT reduces to INTEGER KNAPSACK with `s(u) = v(u)`](sat-dec-poly-many-one-red-integer-knapsa.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP10], comment; Lueker (1975).
