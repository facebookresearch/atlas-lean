# Even–Tarjan and Reisch: generalized Hex is PSPACE-complete

Deciding who wins the Shannon switching game on the vertices of a graph, from the empty position with the connecting player moving first, is PSPACE-complete (Even and Tarjan); deciding the outcome of a given Hex position on an $n \times n$ board is also PSPACE-complete (Reisch).

**Theorem (Even and Tarjan, 1976; Reisch, 1981).** (i) In the *Shannon switching game on vertices*, an instance is a finite undirected graph $G$ with two distinguished vertices $s \ne t$. Two players, *short* and *cut*, alternately select vertices of $G$ other than $s$ and $t$ that neither player has selected before, short moving first. Short wins if some of the vertices selected by short, together with $s$ and $t$, form a path between $s$ and $t$; cut wins if every path between $s$ and $t$ contains a vertex selected by cut. Since play ends after at most $|V(G)| - 2$ moves with exactly one of these outcomes, every play has a winner. Deciding whether short has a winning strategy is complete for $\mathrm{PSPACE}$ under logspace reductions, and it remains $\mathrm{PSPACE}$-complete for graphs whose vertices all have degree at most $5$. (ii) *Hex* is played on an $n \times n$ rhombus of hexagonal cells; each player owns one pair of opposite sides and claims empty cells in turn, and a player wins by connecting its two sides by a chain of its own cells. A Hex position is a colouring of some cells by the two players together with the player to move. Deciding, given $n$ and a Hex position, whether the player to move has a winning strategy is $\mathrm{PSPACE}$-complete.

## Expansion

Membership in $\mathrm{PSPACE}$, for both games: every play lasts at most as many moves as there are empty vertices or cells, so a depth-first evaluation of the game tree, in which a position with short (or the player to move) to move is winning if some move leads to a winning position and a position with the opponent to move is winning if every move does, needs space polynomial in the input. Even and Tarjan's hardness proof reduces the evaluation of quantified Boolean formulas: a ladder of foursomes of vertices in which the player holding the initiative (short for blocks of existentially quantified variables, cut for universally quantified ones) selects vertices representing truth values while the opponent's replies are forced, quantifier vertices passing the initiative between blocks; the ladder feeds a binary tree representing the conjunction, whose leaves are three-level trees representing the clauses, so that under normal play short wins exactly when the formula is true, and neither player gains by deviating. They also derive that the Shannon switching game on the edges of a directed graph is $\mathrm{PSPACE}$-complete.

For Hex, the main step of Reisch's proof is to establish $\mathrm{PSPACE}$-completeness for planar graphs and then to realize such planar instances as positions on the Hex board. On a completely filled Hex board exactly one player has a winning chain, so in a Hex position the opponent's winning condition is precisely to block every chain of the player to move; this is what lets a connect-or-block game on a planar graph be transferred to Hex.

Key unstated prerequisites needed before this node is ready for formalization:

- The $\mathrm{PSPACE}$-completeness of quantified Boolean formulas and the depth-first evaluation of games of polynomially bounded length.
- Even and Tarjan's ladder-and-tree gadgets and the proof that neither player gains by deviating from normal play.
- A planar connect-or-block game proved $\mathrm{PSPACE}$-complete and an embedding of its instances as Hex positions on a rhombic board.
- The Hex theorem: a completely coloured Hex board contains a winning chain for exactly one player.

## Depends on

- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- Shimon Even and Robert Endre Tarjan, "A combinatorial problem which is complete in polynomial space", *Journal of the ACM* 23(4), 1976, 710–719, [https://doi.org/10.1145/321978.321989](https://doi.org/10.1145/321978.321989) (Section 1 for the game; Section 2 for the polynomial-space algorithm with short moving first; Sections 3 to 6 for the reduction; Section 7 for log-space completeness, the degree-$5$ restriction and the directed edge game).
- Stefan Reisch, "Hex ist PSPACE-vollständig", *Acta Informatica* 15(2), 1981, 167–191, [https://doi.org/10.1007/BF00288964](https://doi.org/10.1007/BF00288964) (main theorem).
- Erik D. Demaine and Robert A. Hearn, "Playing games with algorithms: algorithmic combinatorial game theory", in *Games of No Chance 3*, Mathematical Sciences Research Institute Publications 56, Cambridge University Press, 2009, 3–56, [https://library.slmath.org/books/Book56/files/10demaine.pdf](https://library.slmath.org/books/Book56/files/10demaine.pdf) (Section 4.1, the rules of Hex, the absence of ties, and the account of Reisch's result for positions on the diamond-shaped board, whose main milestone is completeness for planar graphs).
