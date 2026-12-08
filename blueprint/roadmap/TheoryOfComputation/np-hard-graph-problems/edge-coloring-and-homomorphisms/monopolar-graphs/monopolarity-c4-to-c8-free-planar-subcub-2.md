# MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3 is NP-complete

The decision problem MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3 is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Le and Nevries (2011, 2014).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3 belongs to NP](monopolarity-c4-to-c8-free-planar-subcub-2-2.md), and [SAT reduces to MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3](sat-dec-poly-many-one-red-monopolarity-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3](monopolarity-c4-to-c8-free-planar-subcub.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3 belongs to NP](monopolarity-c4-to-c8-free-planar-subcub-2-2.md)
- [SAT reduces to MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3](sat-dec-poly-many-one-red-monopolarity-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
