# CONJUNCTIVE SATISFIABILITY WITH OFFSETS is NP-complete

The decision problem [CONJUNCTIVE SATISFIABILITY WITH OFFSETS](conjunctive-satisfiability-offsets-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONJUNCTIVE SATISFIABILITY WITH OFFSETS belongs to NP](conjunctive-satisfiability-offsets-mem-n.md), and [SAT reduces to CONJUNCTIVE SATISFIABILITY WITH OFFSETS](sat-dec-poly-many-one-red-conjunctive-sa-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Conjunctive Satisfiability Offsets Dec](conjunctive-satisfiability-offsets-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONJUNCTIVE SATISFIABILITY WITH OFFSETS belongs to NP](conjunctive-satisfiability-offsets-mem-n.md)
- [SAT reduces to CONJUNCTIVE SATISFIABILITY WITH OFFSETS](sat-dec-poly-many-one-red-conjunctive-sa-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO16]; Chan (1977), Theorems 2 and 4.
