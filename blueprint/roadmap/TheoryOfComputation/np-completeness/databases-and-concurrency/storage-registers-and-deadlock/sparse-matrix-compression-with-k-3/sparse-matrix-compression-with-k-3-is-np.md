# SPARSE MATRIX COMPRESSION with `K = 3` is NP-complete

The decision problem [SPARSE MATRIX COMPRESSION with `K = 3`](sparse-matrix-compression-kthree-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SPARSE MATRIX COMPRESSION with `K = 3` belongs to NP](sparse-matrix-compression-kthree-mem-np.md), and [SAT reduces to SPARSE MATRIX COMPRESSION with `K = 3`](sat-dec-poly-many-one-red-sparse-matrix.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Sparse Matrix Compression KThree Dec](sparse-matrix-compression-kthree-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SPARSE MATRIX COMPRESSION with `K = 3` belongs to NP](sparse-matrix-compression-kthree-mem-np.md)
- [SAT reduces to SPARSE MATRIX COMPRESSION with `K = 3`](sat-dec-poly-many-one-red-sparse-matrix.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR13]; Even, Lichtenstein and Shiloach (1977).
