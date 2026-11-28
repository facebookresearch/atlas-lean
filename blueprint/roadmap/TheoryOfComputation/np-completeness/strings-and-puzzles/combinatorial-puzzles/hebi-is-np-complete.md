# HEBI is NP-complete

The decision problem [HEBI](hebi-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HEBI belongs to NP](hebi-mem-np.md), and [SAT reduces to HEBI](sat-dec-poly-many-one-red-hebi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hebi Dec](hebi-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HEBI belongs to NP](hebi-mem-np.md)
- [SAT reduces to HEBI](sat-dec-poly-many-one-red-hebi.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kanehiro and Takenaga (2015).
