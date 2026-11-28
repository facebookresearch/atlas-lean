# RENAMABLE HORN SUBFORMULA is NP-complete

The decision problem [RENAMABLE HORN SUBFORMULA](renamable-horn-subformula-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RENAMABLE HORN SUBFORMULA belongs to NP](renamable-horn-subformula-mem-np.md), and [SAT reduces to RENAMABLE HORN SUBFORMULA](sat-dec-poly-many-one-red-renamable-horn.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Renamable Horn Subformula Dec](renamable-horn-subformula-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RENAMABLE HORN SUBFORMULA belongs to NP](renamable-horn-subformula-mem-np.md)
- [SAT reduces to RENAMABLE HORN SUBFORMULA](sat-dec-poly-many-one-red-renamable-horn.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM RENAMABLE HORN SUBFORMULA; Boros (1999).
