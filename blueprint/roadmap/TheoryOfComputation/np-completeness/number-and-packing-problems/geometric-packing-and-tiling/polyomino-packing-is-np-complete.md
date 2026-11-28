# POLYOMINO PACKING is NP-complete

The decision problem [POLYOMINO PACKING](polyomino-packing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POLYOMINO PACKING belongs to NP](polyomino-packing-mem-np.md), and [SAT reduces to POLYOMINO PACKING](sat-dec-poly-many-one-red-polyomino-pack.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Polyomino Packing Dec](polyomino-packing-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POLYOMINO PACKING belongs to NP](polyomino-packing-mem-np.md)
- [SAT reduces to POLYOMINO PACKING](sat-dec-poly-many-one-red-polyomino-pack.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine and Demaine (2007), Theorem 1 and Corollary 3.
