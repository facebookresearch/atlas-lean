# RECTILINEAR PICTURE COMPRESSION is NP-complete

The decision problem [RECTILINEAR PICTURE COMPRESSION](rectilinear-picture-compression-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTILINEAR PICTURE COMPRESSION belongs to NP](rectilinear-picture-compression-mem-np.md), and [SAT reduces to RECTILINEAR PICTURE COMPRESSION](sat-dec-poly-many-one-red-rectilinear-pi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rectilinear Picture Compression Dec](rectilinear-picture-compression-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECTILINEAR PICTURE COMPRESSION belongs to NP](rectilinear-picture-compression-mem-np.md)
- [SAT reduces to RECTILINEAR PICTURE COMPRESSION](sat-dec-poly-many-one-red-rectilinear-pi.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR25] (Masek, 1978).
