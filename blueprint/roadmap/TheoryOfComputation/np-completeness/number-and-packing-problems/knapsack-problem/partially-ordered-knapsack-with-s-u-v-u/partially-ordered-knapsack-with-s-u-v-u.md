# PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)` is NP-complete

The decision problem [PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)`](partially-ordered-knapsack-equal-size-va.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)` belongs to NP](partially-ordered-knapsack-equal-size-va-2.md), and [CLIQUE reduces to PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)`](clique-dec-poly-many-one-red-partially-o.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partially Ordered Knapsack Equal Size Value Dec](partially-ordered-knapsack-equal-size-va.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)` belongs to NP](partially-ordered-knapsack-equal-size-va-2.md)
- [CLIQUE reduces to PARTIALLY ORDERED KNAPSACK with `s(u) = v(u)`](clique-dec-poly-many-one-red-partially-o.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP12], comment; Johnson and Niemi (1983).
