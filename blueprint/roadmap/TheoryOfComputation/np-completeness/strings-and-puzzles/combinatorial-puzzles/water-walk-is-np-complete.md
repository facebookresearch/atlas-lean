# WATER WALK is NP-complete

The decision problem [WATER WALK](water-walk-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WATER WALK belongs to NP](water-walk-mem-np.md), and [SAT reduces to WATER WALK](sat-dec-poly-many-one-red-water-walk.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Water Walk Dec](water-walk-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WATER WALK belongs to NP](water-walk-mem-np.md)
- [SAT reduces to WATER WALK](sat-dec-poly-many-one-red-water-walk.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Eua-anant, Apinyanon, Jirachaisri, Ruangsuksriwong and Ruangwises (2025).
