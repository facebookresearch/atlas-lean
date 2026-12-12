# Schaefer: Node Kayles is PSPACE-complete

Deciding whether the first player wins Node Kayles on a given finite graph, where the players alternately pick a vertex not equal or adjacent to any picked vertex and the player unable to move loses, is PSPACE-complete; Schaefer proves several further two-person games PSPACE-complete.

**Theorem (Schaefer, 1978).** *Node Kayles* is played on a finite undirected graph $G$. The two players alternately select a vertex of $G$ that is neither already selected nor adjacent to an already selected vertex; equivalently, the selected vertices always form an independent set, and each move enlarges it. The player who cannot move loses (normal play). Every play ends after at most $|V(G)|$ moves, so exactly one player wins. Deciding, given $G$, whether the first player has a winning strategy is $\mathrm{PSPACE}$-complete. The same holds for a partizan variant in which each vertex is coloured for one of the two players and only that player may select it, and for several further two-person perfect-information games of the source on propositional formulas, on families of sets and on graphs.

## Expansion

Membership: a position is the set of selected vertices together with the player to move, and plays have length at most $|V(G)|$, so a depth-first evaluation of the game tree (a position is a win for the player to move exactly when some legal move leads to a position that is a loss for the next player to move, and a position with no legal move is a loss for the player to move) uses polynomial space. Hardness is proved by polynomial-time reductions whose starting point is the evaluation of quantified Boolean formulas, which is $\mathrm{PSPACE}$-complete; a formal proof must fix the intermediate games of the chain, their exact rules for selecting variables and determining the winner, and the graph gadgets of the last step.

Key unstated prerequisites needed before this node is ready for formalization:

- Node Kayles as a game on independent sets, and the polynomial-space evaluation of games of polynomially bounded length.
- The $\mathrm{PSPACE}$-completeness of quantified Boolean formulas.
- The source's chain of reductions to Node Kayles, with the exact rules of each intermediate game and the proof that every step preserves the winner.

## Depends on

- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Proof depends on

- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Sources

- Thomas J. Schaefer, "On the complexity of some two-person perfect-information games", *Journal of Computer and System Sciences* 16(2), 1978, 185–225, [https://doi.org/10.1016/0022-0000%2878%2990045-4](https://doi.org/10.1016/0022-0000%2878%2990045-4) (main theorems).
- Erik D. Demaine and Robert A. Hearn, "Playing games with algorithms: algorithmic combinatorial game theory", in *Games of No Chance 3*, Mathematical Sciences Research Institute Publications 56, Cambridge University Press, 2009, 3–56, [https://library.slmath.org/books/Book56/files/10demaine.pdf](https://library.slmath.org/books/Book56/files/10demaine.pdf) (Section 4.2: Schaefer's PSPACE-completeness of Node Kayles and of its partizan version, among more than a dozen games on formulas, sets and graphs).
