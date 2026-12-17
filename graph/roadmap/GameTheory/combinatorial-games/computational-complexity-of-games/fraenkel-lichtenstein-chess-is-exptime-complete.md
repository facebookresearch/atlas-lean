# Fraenkel–Lichtenstein: generalized chess is EXPTIME-complete

Deciding whether a given side can force checkmate from an arbitrary position of chess generalized to an $n \times n$ board is EXPTIME-complete, by a reduction from Stockmeyer and Chandra's formula game $G_3$, so some positions require time exponential in the input size.

**Theorem (Fraenkel and Lichtenstein, 1981).** *Generalized chess* is played on an $n \times n$ board by White and Black with the pieces of chess (pawns, knights, bishops, rooks, queens and one king per side), each moving and capturing as in $8 \times 8$ chess, a pawn reaching the last rank becoming any piece of its colour other than a pawn or a king; the source's class of games lets the numbers of pawns, rooks, bishops and queens of each colour grow as a fractional power of $n$. A *position* is a placement of pieces on the board together with the side to move, encoded densely: the $n^2$ squares are listed in a fixed order, each with its content (empty or one of the $12$ piece types), followed by the side to move, so the encoding length is $|\pi| = \Theta(n^2)$ and $n$ is determined by it. History-dependent rules (castling rights, capture en passant, and draws by repetition or by a bound on the number of moves) are not part of the model; a play is won by the side that checkmates the opposing king; stalemate and a play that never ends are wins for neither side. Let $Q$ be the problem: given $n$ and a position, can White force a win, that is, does White have a strategy that checkmates Black after finitely many moves against every play of Black? (The same holds with the roles of the colours exchanged.) Then $Q$ is $\mathrm{EXPTIME}$-complete under polynomial-time reductions. Consequently there is a constant $c > 0$ such that every deterministic algorithm for $Q$ runs for more than $2^{|\pi|^{c}}$ steps on infinitely many positions $\pi$, where $|\pi| = \Theta(n^2)$ is the length of the dense encoding; in particular the running time is not bounded by $2^{n^{c}}$ on these positions. With a sparse encoding that lists only the occupied squares, membership in $\mathrm{EXPTIME}$ still holds, because captures only remove pieces and promotion replaces a pawn, so from a position with $m$ listed pieces at most $(13 n^2)^{m}$ configurations are reachable, which is exponential in the length $\Omega(m + \log n)$ of that encoding; the hardness reduction and the time lower bound are stated for the dense encoding.

## Expansion

Membership: there are at most $13^{n^2}$ board configurations, hence at most $2 \cdot 13^{n^2} = 2^{O(|\pi|)}$ positions in the dense encoding. Since the position graph has cycles, the set of positions from which White forces a win is computed as the least fixed point (attractor) of the controllable-predecessor operator: a position with White to move is added if some legal White move checkmates Black or leads to a position already in the set, and a position with Black to move is added if Black is checkmated there, or if Black has a legal move and every legal Black move leads to a position already in the set. The iteration stabilizes after at most $2 \cdot 13^{n^2}$ rounds, each computable in time exponential in $n^2$, hence in $|\pi|$, and positions from which play can be prolonged forever stay outside the set.

Hardness reduces $G_3$ to $Q$: from a $G_3$ instance with 12-DNF formulas $\mathrm{W\text{-}LOSE}$ and $\mathrm{B\text{-}LOSE}$, the source builds a position in which all pieces are deadlocked except, for each variable, one rook and two queens. Each rook has two legal places in its channel encoding the truth value of its variable; when a player's losing formula becomes true, the opponent's queens can pass through the clause channels, sacrifice all but one of themselves at an "altar", and checkmate the king through a delay line, while clock channels give the other side a mate exactly one move too late; any deviation from faithful simulation lets the opponent win through the clock mechanisms. The board has side $O(p + q)$, where $p$ and $q$ are the numbers of conjunctive clauses of the two formulas, so the reduction runs in polynomial time with polynomial size blow-up. The time lower bound then follows as for $G_3$: choose $L \in \mathrm{EXPTIME}$ outside deterministic time $2^{n}$ by the time hierarchy theorem, compose the reduction from $L$ to $G_3$ with this one (total size blow-up $|\pi| \le |x|^{a} + a$ for the dense encoding of the produced position), and take $c < 1/a$.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal rule set for generalized chess on configurations with the side to move, including checkmate and the convention that infinite play is not a win.
- Reachability games on finite graphs and the attractor characterization of the winning region.
- The $\mathrm{EXPTIME}$-completeness of $G_3$ and the source's gadgets (Boolean controllers, switches, clause, clock and coup-de-grâce channels) with their timing analysis.
- A deterministic time hierarchy theorem separating $2^{n}$ from a larger exponential bound, together with the polynomial size bound of the composed reduction.

## Depends on

- [Stockmeyer–Chandra: the formula game $G_3$ is EXPTIME-complete](stockmeyer-chandra-provably-difficult-games.md)
- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)

## Proof depends on

- [Stockmeyer–Chandra: the formula game $G_3$ is EXPTIME-complete](stockmeyer-chandra-provably-difficult-games.md)
- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)
- [Exponential-time membership](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/in-exptime.md)

## Sources

- Aviezri S. Fraenkel and David Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *Journal of Combinatorial Theory, Series A* 31(2), 1981, 199–214, [https://doi.org/10.1016/0097-3165%2881%2990016-9](https://doi.org/10.1016/0097-3165%2881%2990016-9) (main theorem).
- Aviezri S. Fraenkel and David Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *Automata, Languages and Programming (ICALP 1981)*, Lecture Notes in Computer Science 115, Springer, 1981, 278–293, [https://doi.org/10.1007/3-540-10843-2_23](https://doi.org/10.1007/3-540-10843-2_23) (Section 1 for the class of generalized chess games; Section 2 for the problem $Q$, the bound $13^{n^2}$ on configurations and the game $G_3$; Sections 2 to 4 for the construction and its analysis; Section 5 for the board size $O(p + q)$).
