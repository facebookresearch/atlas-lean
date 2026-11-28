# REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA is NP-complete

The decision problem [REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA](reduction-of-incompletely-specified-auto-4.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA belongs to NP](reduction-of-incompletely-specified-auto-5.md), and [SAT reduces to REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA](sat-dec-poly-many-one-red-reduction-of-i-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Reduction Of Incompletely Specified Automata Dec](reduction-of-incompletely-specified-auto-4.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA belongs to NP](reduction-of-incompletely-specified-auto-5.md)
- [SAT reduces to REDUCTION OF INCOMPLETELY SPECIFIED AUTOMATA](sat-dec-poly-many-one-red-reduction-of-i-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL7]; Pfleeger (1973).
