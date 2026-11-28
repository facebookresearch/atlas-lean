# KINGDOMINO (K-TILING) is NP-complete

The decision problem [KINGDOMINO (K-TILING)](kingdomino-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KINGDOMINO (K-TILING) belongs to NP](kingdomino-mem-np.md), and [SAT reduces to KINGDOMINO (K-TILING)](sat-dec-poly-many-one-red-kingdomino.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Kingdomino Dec](kingdomino-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KINGDOMINO (K-TILING) belongs to NP](kingdomino-mem-np.md)
- [SAT reduces to KINGDOMINO (K-TILING)](sat-dec-poly-many-one-red-kingdomino.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Nguyen, Perrot and Vallet (2020), Section 3 and Theorem 1.
