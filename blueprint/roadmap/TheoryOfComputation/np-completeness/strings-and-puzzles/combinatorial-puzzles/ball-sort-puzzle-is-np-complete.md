# BALL SORT PUZZLE is NP-complete

The decision problem [BALL SORT PUZZLE](ball-sort-puzzle-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALL SORT PUZZLE belongs to NP](ball-sort-puzzle-mem-np.md), and [SAT reduces to BALL SORT PUZZLE](sat-dec-poly-many-one-red-ball-sort-puzz.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ball Sort Puzzle Dec](ball-sort-puzzle-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BALL SORT PUZZLE belongs to NP](ball-sort-puzzle-mem-np.md)
- [SAT reduces to BALL SORT PUZZLE](sat-dec-poly-many-one-red-ball-sort-puzz.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ito et al. (2023), Theorem 9.
