# GENERALIZED PYRAMID SOLITAIRE is NP-complete

The decision problem [GENERALIZED PYRAMID SOLITAIRE](pyramid-solitaire-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED PYRAMID SOLITAIRE belongs to NP](pyramid-solitaire-mem-np.md), and [SAT reduces to GENERALIZED PYRAMID SOLITAIRE](sat-dec-poly-many-one-red-pyramid-solita.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Pyramid Solitaire Dec](pyramid-solitaire-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED PYRAMID SOLITAIRE belongs to NP](pyramid-solitaire-mem-np.md)
- [SAT reduces to GENERALIZED PYRAMID SOLITAIRE](sat-dec-poly-many-one-red-pyramid-solita.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Iwamoto and Matsui (2013).
