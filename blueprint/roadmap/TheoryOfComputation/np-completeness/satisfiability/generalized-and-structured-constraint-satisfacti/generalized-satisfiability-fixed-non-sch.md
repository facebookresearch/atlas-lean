# GENERALIZED SATISFIABILITY, FIXED NON-SCHAEFER RELATIONS is NP-complete

For every
fixed well-formed sequence `S` of nonempty relations satisfying none of Schaefer's six
alternatives, GENERALIZED SATISFIABILITY over `S` is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED SATISFIABILITY, FIXED NON-SCHAEFER RELATIONS belongs to NP](generalized-satisfiability-fixed-mem-np.md), and [SAT reduces to GENERALIZED SATISFIABILITY, FIXED NON-SCHAEFER RELATIONS](sat-dec-poly-many-one-red-generalized-sa-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Generalized Satisfiability Fixed Dec](generalized-satisfiability-fixed-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED SATISFIABILITY, FIXED NON-SCHAEFER RELATIONS belongs to NP](generalized-satisfiability-fixed-mem-np.md)
- [SAT reduces to GENERALIZED SATISFIABILITY, FIXED NON-SCHAEFER RELATIONS](sat-dec-poly-many-one-red-generalized-sa-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
