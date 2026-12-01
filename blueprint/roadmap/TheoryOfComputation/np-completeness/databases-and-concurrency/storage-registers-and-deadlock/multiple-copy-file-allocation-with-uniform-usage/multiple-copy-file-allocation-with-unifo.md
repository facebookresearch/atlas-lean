# MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs is NP-complete

The decision problem [MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs](multiple-copy-file-allocation-uniform-co.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs belongs to NP](multiple-copy-file-allocation-uniform-co-2.md), and [SAT reduces to MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs](sat-dec-poly-many-one-red-multiple-copy.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Multiple Copy File Allocation Uniform Costs Dec](multiple-copy-file-allocation-uniform-co.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs belongs to NP](multiple-copy-file-allocation-uniform-co-2.md)
- [SAT reduces to MULTIPLE COPY FILE ALLOCATION with uniform usages and storage costs](sat-dec-poly-many-one-red-multiple-copy.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR6], comment (Van Sickle and Chandy, 1977).
