# MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum degree 3 is NP-complete

The decision problem MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of
maximum degree 3 is NP-complete: it belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND51], comment; Kariv and Hakimi (1979).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MIN-SUM MULTICENTER belongs to NP with unit weights and lengths on planar graphs of maximum degree 3](min-sum-multicenter-unit-planar-max-degr-2-2.md), and [SAT reduces to MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum degree 3](sat-dec-poly-many-one-red-min-sum-multic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum degree 3](min-sum-multicenter-unit-planar-max-degr.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MIN-SUM MULTICENTER belongs to NP with unit weights and lengths on planar graphs of maximum degree 3](min-sum-multicenter-unit-planar-max-degr-2-2.md)
- [SAT reduces to MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum degree 3](sat-dec-poly-many-one-red-min-sum-multic.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
