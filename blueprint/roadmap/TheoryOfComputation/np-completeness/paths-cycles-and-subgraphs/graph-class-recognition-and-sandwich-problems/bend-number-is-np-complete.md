# BEND NUMBER is NP-complete

The decision problem [BEND NUMBER](bend-number-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BEND NUMBER belongs to NP](bend-number-mem-np.md), and [SAT reduces to BEND NUMBER](sat-dec-poly-many-one-red-bend-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Bend Number Dec](bend-number-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BEND NUMBER belongs to NP](bend-number-mem-np.md)
- [SAT reduces to BEND NUMBER](sat-dec-poly-many-one-red-bend-number.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garg and Tamassia (2001); Crescenzi and Kann, MINIMUM BEND NUMBER.
