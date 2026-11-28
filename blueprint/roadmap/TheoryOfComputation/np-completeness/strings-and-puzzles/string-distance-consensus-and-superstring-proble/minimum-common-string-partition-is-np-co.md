# MINIMUM COMMON STRING PARTITION is NP-complete

The decision problem [MINIMUM COMMON STRING PARTITION](minimum-common-string-partition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM COMMON STRING PARTITION belongs to NP](minimum-common-string-partition-mem-np.md), and [SAT reduces to MINIMUM COMMON STRING PARTITION](sat-dec-poly-many-one-red-minimum-common.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Common String Partition Dec](minimum-common-string-partition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM COMMON STRING PARTITION belongs to NP](minimum-common-string-partition-mem-np.md)
- [SAT reduces to MINIMUM COMMON STRING PARTITION](sat-dec-poly-many-one-red-minimum-common.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Goldstein, Kolman and Zheng (2005), Theorem 2.2.
