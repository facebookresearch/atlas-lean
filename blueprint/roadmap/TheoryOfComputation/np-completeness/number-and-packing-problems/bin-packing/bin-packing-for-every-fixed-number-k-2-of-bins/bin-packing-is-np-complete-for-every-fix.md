# BIN PACKING is NP-complete for every fixed number `K ≥ 2` of bins

For every `K : ℕ` with `2 ≤ K`, the decision problem [BIN PACKING](bin-packing-fixed-bins-dec.md) at `K` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins](bin-packing-fixed-bins-mem-np.md), and [PARTITION reduces to BIN PACKING for every fixed number `K ≥ 2` of bins](partition-dec-poly-many-one-red-bin-pack-2.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Bin Packing Fixed Bins Dec](bin-packing-fixed-bins-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins](bin-packing-fixed-bins-mem-np.md)
- [PARTITION reduces to BIN PACKING for every fixed number `K ≥ 2` of bins](partition-dec-poly-many-one-red-bin-pack-2.md)
- [PARTITION is NP-complete](../../partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR1], comment; Karp (1972), PARTITION.
