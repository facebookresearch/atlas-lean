# Rolling a die over a fully labeled board in polynomial time

**Question (TOPP 68).** Is there an algorithm that, given $m$, $n$ and the labels of a [fully labeled rectangular board](rolling-a-die-over-a-fully-labeled-rectangular-board.md) $R = \{0, \dots, m-1\} \times \{0, \dots, n-1\}$, decides in time polynomial in $mn$ whether the board has a solution, that is, whether the die can be rolled from the corner cell over every cell of $R$ exactly once with the cell's label on top at each visit? Equivalently, is this decision problem in [P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)?

The variant in which only an arbitrary connected set of cells is labeled and the remaining cells are free, visited any number of times with any label on top, is a different problem and is not part of the question.

## Depends on

- [Rolling a die over a fully labeled rectangular board](rolling-a-die-over-a-fully-labeled-rectangular-board.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 68 asks for the complexity of this problem and, under Partial and Related Results, separates it from the variant with free cells and reports that its conjecture on uniquely rollable boards is settled for all boards with side lengths at most $8$. For boards with labeled and free cells, Buchin et al. prove that rolling along a path or a cycle is NP-complete (Theorem 3); they leave open the case in which every cell is labeled, even when the labels also fix the orientation of the die (§4).

## Sources

- [The Open Problems Project, problem 68](https://topp.openproblem.net/p68), source file `Problems/P.000068` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
- K. Buchin, M. Buchin, E. D. Demaine, M. L. Demaine, D. El-Khechen, S. P. Fekete, C. Knauer, A. Schulz and P. Taslakian, "On rolling cube puzzles", *Proceedings of the 19th Canadian Conference on Computational Geometry* (CCCG 2007), 141–144, <https://cccg.ca/proceedings/2007/05b5.pdf>: Theorem 3 and §4.
