# YIN-YANG is NP-complete

The decision problem [YIN-YANG](yin-yang-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [YIN-YANG belongs to NP](yin-yang-mem-np.md), and [SAT reduces to YIN-YANG](sat-dec-poly-many-one-red-yin-yang.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Yin Yang Dec](yin-yang-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [YIN-YANG belongs to NP](yin-yang-mem-np.md)
- [SAT reduces to YIN-YANG](sat-dec-poly-many-one-red-yin-yang.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine, Lynch, Rudoy and Uno (2021).
