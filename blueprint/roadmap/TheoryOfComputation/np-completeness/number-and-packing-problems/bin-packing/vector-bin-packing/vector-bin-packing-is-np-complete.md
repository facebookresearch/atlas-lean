# VECTOR BIN PACKING is NP-complete

The decision problem [VECTOR BIN PACKING](vector-bin-packing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VECTOR BIN PACKING belongs to NP](vector-bin-packing-mem-np.md), and [SAT reduces to VECTOR BIN PACKING](sat-dec-poly-many-one-red-vector-bin-pac.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Vector Bin Packing Dec](vector-bin-packing-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [VECTOR BIN PACKING belongs to NP](vector-bin-packing-mem-np.md)
- [SAT reduces to VECTOR BIN PACKING](sat-dec-poly-many-one-red-vector-bin-pac.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Woeginger (1997); Garey, Graham, Johnson and Yao (1976); Garey and Johnson (1979), [SR1] (the case `d = 1`).
