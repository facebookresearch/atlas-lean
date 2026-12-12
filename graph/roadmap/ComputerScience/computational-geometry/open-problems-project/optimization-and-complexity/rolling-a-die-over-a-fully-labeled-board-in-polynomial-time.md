# Rolling a die over a fully labeled board in polynomial time

**Question (TOPP 68).** Is there an algorithm that, given $m$, $n$ and the labels of a [fully labeled rectangular board](rolling-a-die-over-a-fully-labeled-rectangular-board.md) $R = \{0, \dots, m-1\} \times \{0, \dots, n-1\}$, decides in time polynomial in $mn$ whether the board has a solution, that is, whether the die can be rolled from the corner cell over every cell of $R$ exactly once with the cell's label on top at each visit? Equivalently, is this decision problem in [P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)?

The variant in which only an arbitrary connected set of cells is labeled and the remaining cells are free, visited any number of times with any label on top, is a different problem and is not part of the question.

## Depends on

- [Rolling a die over a fully labeled rectangular board](rolling-a-die-over-a-fully-labeled-rectangular-board.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the computational complexity of solving an instance of this problem?" (Statement). "The original posed problem labeled an arbitrary connected set $S$ of squares, rather than a rectangular board $R$; the cells outside of $S$ are free, and may be visited any number of times with any number on the die top. That former problem is solved in" Buchin et al., "which establishes that, as conjectured, the problem is NP-complete"; "The uniquely-rollable conjecture is settled for all boards with side lengths at most 8" (Partial and Related Results). Buchin et al. prove: "Deciding whether a die can roll along a path or cycle over a board with labeled and free cells is NP-complete" (Theorem 3), and write that "It remains open whether a polynomial-time algorithm can determine Hamiltonicity of a board, even when all the cells are labeled and when the labeling specifies the orientation of the die" (§4).

## Sources

- [The Open Problems Project, problem 68](https://topp.openproblem.net/p68), source file `Problems/P.000068` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open") and Partial and Related Results.
- K. Buchin, M. Buchin, E. D. Demaine, M. L. Demaine, D. El-Khechen, S. P. Fekete, C. Knauer, A. Schulz and P. Taslakian, "On rolling cube puzzles", *Proceedings of the 19th Canadian Conference on Computational Geometry* (CCCG 2007), 141–144, <https://cccg.ca/proceedings/2007/05b5.pdf>: Theorem 3 and §4.
