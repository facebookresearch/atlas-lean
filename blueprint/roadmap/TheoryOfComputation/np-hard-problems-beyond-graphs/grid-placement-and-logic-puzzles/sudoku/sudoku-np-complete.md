# SUDOKU is NP-complete

The decision problem SUDOKU lies in NP, and every decision problem
in NP has a polynomial-time many-one reduction to SUDOKU.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SUDOKU belongs to NP](sudoku-mem-np.md), and [SAT reduces to SUDOKU](sat-dec-poly-many-one-red-sudoku.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SUDOKU as a decision problem](sudoku-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SUDOKU belongs to NP](sudoku-mem-np.md)
- [SAT reduces to SUDOKU](sat-dec-poly-many-one-red-sudoku.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Takayuki Yato and Takahiro Seta, "Complexity and completeness of finding another solution and its application to puzzles" (2003).
