# INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS is NP-complete for `V = {0, 1}`

The decision problem [INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS](inequivalence-programs-assignments-boole.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS belongs to NP for `V = {0, 1}`](inequivalence-programs-assignments-boole-2.md), and [SAT reduces to INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS for `V = {0, 1}`](sat-dec-poly-many-one-red-inequivalence.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Inequivalence Programs Assignments Boolean Dec](inequivalence-programs-assignments-boole.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS belongs to NP for `V = {0, 1}`](inequivalence-programs-assignments-boole-2.md)
- [SAT reduces to INEQUIVALENCE OF PROGRAMS WITH ASSIGNMENTS for `V = {0, 1}`](sat-dec-poly-many-one-red-inequivalence.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [PO12]; Downey and Sethi (1976).
