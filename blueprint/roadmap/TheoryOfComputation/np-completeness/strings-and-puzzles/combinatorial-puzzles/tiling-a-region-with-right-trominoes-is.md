# TILING A REGION WITH RIGHT TROMINOES is NP-complete

The decision problem [TILING A REGION WITH RIGHT TROMINOES](right-tromino-tiling-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TILING A REGION WITH RIGHT TROMINOES belongs to NP](right-tromino-tiling-mem-np.md), and [SAT reduces to TILING A REGION WITH RIGHT TROMINOES](sat-dec-poly-many-one-red-right-tromino.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Right Tromino Tiling Dec](right-tromino-tiling-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TILING A REGION WITH RIGHT TROMINOES belongs to NP](right-tromino-tiling-mem-np.md)
- [SAT reduces to TILING A REGION WITH RIGHT TROMINOES](sat-dec-poly-many-one-red-right-tromino.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Moore and Robson (2001), Section 3.
