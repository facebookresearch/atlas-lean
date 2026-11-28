# SUMPLETE is NP-complete

The decision problem [SUMPLETE](sumplete-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SUMPLETE belongs to NP](sumplete-mem-np.md), and [SAT reduces to SUMPLETE](sat-dec-poly-many-one-red-sumplete.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Sumplete Dec](sumplete-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SUMPLETE belongs to NP](sumplete-mem-np.md)
- [SAT reduces to SUMPLETE](sat-dec-poly-many-one-red-sumplete.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Hatsugai, Ruangwises, Asano and Abe (2024); Ruangwises (2023).
