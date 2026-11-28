# BLOCK SORTING is NP-complete

The decision problem [BLOCK SORTING](block-sorting-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BLOCK SORTING belongs to NP](block-sorting-mem-np.md), and [SAT reduces to BLOCK SORTING](sat-dec-poly-many-one-red-block-sorting.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Block Sorting Dec](block-sorting-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BLOCK SORTING belongs to NP](block-sorting-mem-np.md)
- [SAT reduces to BLOCK SORTING](sat-dec-poly-many-one-red-block-sorting.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Bein, Larmore, Latifi and Sudborough (2002, 2003); Narayanaswamy and Roy (2011), Section 2.
