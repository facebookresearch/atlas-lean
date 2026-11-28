# TILING A POLYGON WITH L- AND I-TROMINOES is NP-complete

The decision problem [TILING A POLYGON WITH L- AND I-TROMINOES](li-tromino-tiling-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TILING A POLYGON WITH L- AND I-TROMINOES belongs to NP](li-tromino-tiling-mem-np.md), and [SAT reduces to TILING A POLYGON WITH L- AND I-TROMINOES](sat-dec-poly-many-one-red-li-tromino-til.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Li Tromino Tiling Dec](li-tromino-tiling-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TILING A POLYGON WITH L- AND I-TROMINOES belongs to NP](li-tromino-tiling-mem-np.md)
- [SAT reduces to TILING A POLYGON WITH L- AND I-TROMINOES](sat-dec-poly-many-one-red-li-tromino-til.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Horiyama, Ito, Nakatsuka, Suzuki and Uehara (2017), Theorem 3.
