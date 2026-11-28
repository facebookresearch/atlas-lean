# JIGSAW PUZZLE is NP-complete

The decision problem [JIGSAW PUZZLE](jigsaw-puzzle-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JIGSAW PUZZLE belongs to NP](jigsaw-puzzle-mem-np.md), and [SAT reduces to JIGSAW PUZZLE](sat-dec-poly-many-one-red-jigsaw-puzzle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Jigsaw Puzzle Dec](jigsaw-puzzle-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JIGSAW PUZZLE belongs to NP](jigsaw-puzzle-mem-np.md)
- [SAT reduces to JIGSAW PUZZLE](sat-dec-poly-many-one-red-jigsaw-puzzle.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine and Demaine (2007), Corollary 2.
