# DOUBLE CHOCO is NP-complete

The decision problem [DOUBLE CHOCO](double-choco-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOUBLE CHOCO belongs to NP](double-choco-mem-np.md), and [SAT reduces to DOUBLE CHOCO](sat-dec-poly-many-one-red-double-choco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Double Choco Dec](double-choco-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOUBLE CHOCO belongs to NP](double-choco-mem-np.md)
- [SAT reduces to DOUBLE CHOCO](sat-dec-poly-many-one-red-double-choco.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Đurić (2022), Chapter 4.
