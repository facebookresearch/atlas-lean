# PACKING WITH DISCS is NP-complete

The decision problem [PACKING WITH DISCS](packing-with-discs-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PACKING WITH DISCS belongs to NP](packing-with-discs-mem-np.md), and [SAT reduces to PACKING WITH DISCS](sat-dec-poly-many-one-red-packing-with-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Packing With Discs Dec](packing-with-discs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PACKING WITH DISCS belongs to NP](packing-with-discs-mem-np.md)
- [SAT reduces to PACKING WITH DISCS](sat-dec-poly-many-one-red-packing-with-d.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Johnson (1982), problem [14], comment; Fowler, Paterson and Tanimoto (1981).
