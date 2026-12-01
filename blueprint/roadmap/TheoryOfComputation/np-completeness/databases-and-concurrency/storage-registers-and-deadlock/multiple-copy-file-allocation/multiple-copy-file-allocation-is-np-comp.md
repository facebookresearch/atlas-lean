# MULTIPLE COPY FILE ALLOCATION is NP-complete

The decision problem [MULTIPLE COPY FILE ALLOCATION](multiple-copy-file-allocation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE COPY FILE ALLOCATION belongs to NP](multiple-copy-file-allocation-mem-np.md), and [VERTEX COVER reduces to MULTIPLE COPY FILE ALLOCATION](vertex-cover-dec-poly-many-one-red-multi.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Multiple Copy File Allocation Dec](multiple-copy-file-allocation-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE COPY FILE ALLOCATION belongs to NP](multiple-copy-file-allocation-mem-np.md)
- [VERTEX COVER reduces to MULTIPLE COPY FILE ALLOCATION](vertex-cover-dec-poly-many-one-red-multi.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR6] (Van Sickle and Chandy, 1977).
