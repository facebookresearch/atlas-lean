# DYNAMIC STORAGE ALLOCATION with sizes 1 and 2 is NP-complete

The decision problem [DYNAMIC STORAGE ALLOCATION with sizes 1 and 2](dynamic-storage-allocation-sizes-one-two-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DYNAMIC STORAGE ALLOCATION with sizes 1 and 2 belongs to NP](dynamic-storage-allocation-sizes-one-two-4.md), and [SAT reduces to DYNAMIC STORAGE ALLOCATION with sizes 1 and 2](sat-dec-poly-many-one-red-dynamic-storag.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Dynamic Storage Allocation Sizes One Two Dec](dynamic-storage-allocation-sizes-one-two-3.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DYNAMIC STORAGE ALLOCATION with sizes 1 and 2 belongs to NP](dynamic-storage-allocation-sizes-one-two-4.md)
- [SAT reduces to DYNAMIC STORAGE ALLOCATION with sizes 1 and 2](sat-dec-poly-many-one-red-dynamic-storag.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR2], comment (the entry cites Stockmeyer, private communication).
