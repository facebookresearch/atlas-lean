# CROSSWORD PUZZLE CONSTRUCTION is NP-complete

The decision problem [CROSSWORD PUZZLE CONSTRUCTION](crossword-puzzle-construction-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CROSSWORD PUZZLE CONSTRUCTION belongs to NP](crossword-puzzle-construction-mem-np.md), and [SAT reduces to CROSSWORD PUZZLE CONSTRUCTION](sat-dec-poly-many-one-red-crossword-puzz.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Crossword Puzzle Construction Dec](crossword-puzzle-construction-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CROSSWORD PUZZLE CONSTRUCTION belongs to NP](crossword-puzzle-construction-mem-np.md)
- [SAT reduces to CROSSWORD PUZZLE CONSTRUCTION](sat-dec-poly-many-one-red-crossword-puzz.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GP14]; Engel, Holzer, Ruepp, and Sehnke (2012).
