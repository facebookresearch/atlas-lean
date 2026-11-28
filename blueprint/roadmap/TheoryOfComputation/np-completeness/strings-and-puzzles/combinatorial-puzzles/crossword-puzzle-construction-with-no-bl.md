# CROSSWORD PUZZLE CONSTRUCTION with no blank squares is NP-complete

The decision problem [CROSSWORD PUZZLE CONSTRUCTION with no blank squares](crossword-puzzle-construction-no-blank-s.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CROSSWORD PUZZLE CONSTRUCTION with no blank squares belongs to NP](crossword-puzzle-construction-no-blank-s-2.md), and [SAT reduces to CROSSWORD PUZZLE CONSTRUCTION with no blank squares](sat-dec-poly-many-one-red-crossword-puzz-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Crossword Puzzle Construction No Blank Squares Dec](crossword-puzzle-construction-no-blank-s.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CROSSWORD PUZZLE CONSTRUCTION with no blank squares belongs to NP](crossword-puzzle-construction-no-blank-s-2.md)
- [SAT reduces to CROSSWORD PUZZLE CONSTRUCTION with no blank squares](sat-dec-poly-many-one-red-crossword-puzz-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GP14], comment; Lewis and Papadimitriou (1978).
