# BIN PACKING is NP-complete

The bin packing decision problem belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIN PACKING belongs to NP](bin-packing-mem-np.md), and [PARTITION reduces to BIN PACKING](partition-dec-poly-many-one-red-bin-pack.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The bin packing decision problem](bin-packing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIN PACKING belongs to NP](bin-packing-mem-np.md)
- [PARTITION reduces to BIN PACKING](partition-dec-poly-many-one-red-bin-pack.md)
- [PARTITION is NP-complete](../../subset-sum-partition-and-knapsack/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BIN PACKING; David S. Johnson, "Fast algorithms for bin packing" (1974).
