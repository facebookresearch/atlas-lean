# GENERALIZED SATISFIABILITY WITH CONSTANTS is NP-complete

For every fixed well-formed
sequence `S` of relations satisfying none of the alternatives (3)-(6), GENERALIZED SATISFIABILITY
with constants over `S` is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED SATISFIABILITY WITH CONSTANTS belongs to NP](generalized-satisfiability-constants-mem.md), and [SAT reduces to GENERALIZED SATISFIABILITY WITH CONSTANTS](sat-dec-poly-many-one-red-generalized-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Generalized Satisfiability Constants Dec](generalized-satisfiability-constants-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENERALIZED SATISFIABILITY WITH CONSTANTS belongs to NP](generalized-satisfiability-constants-mem.md)
- [SAT reduces to GENERALIZED SATISFIABILITY WITH CONSTANTS](sat-dec-poly-many-one-red-generalized-sa.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
