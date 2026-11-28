# HITORI is NP-complete

The decision problem [HITORI](hitori-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HITORI belongs to NP](hitori-mem-np.md), and [SAT reduces to HITORI](sat-dec-poly-many-one-red-hitori.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hitori Dec](hitori-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HITORI belongs to NP](hitori-mem-np.md)
- [SAT reduces to HITORI](sat-dec-poly-many-one-red-hitori.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Hearn and Demaine (2009), Section 9.2.
