# PARTIAL 3D GRID GRAPH RECOGNITION is NP-complete

The decision problem [PARTIAL 3D GRID GRAPH RECOGNITION](partial-three-dimensional-grid-recogniti.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP](partial-three-dimensional-grid-recogniti-2.md), and [SAT reduces to PARTIAL 3D GRID GRAPH RECOGNITION](sat-dec-poly-many-one-red-partial-three.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partial Three Dimensional Grid Recognition Dec](partial-three-dimensional-grid-recogniti.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP](partial-three-dimensional-grid-recogniti-2.md)
- [SAT reduces to PARTIAL 3D GRID GRAPH RECOGNITION](sat-dec-poly-many-one-red-partial-three.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- de Sá, da Fonseca, Machado and de Figueiredo (2011).
