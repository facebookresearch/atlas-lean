# Robson: generalized checkers is EXPTIME-complete

Deciding whether a given player can force a win from a given position of checkers generalized to an $N \times N$ board, with no rule bounding the length of play, is EXPTIME-complete, and so is finding a best move; any algorithm needs time exponential in a power of $N$.

**Theorem (Robson, 1984).** Generalize checkers (draughts) to an $N \times N$ board with the usual rules: men move one square diagonally forward, kings one square diagonally in either direction; a capture jumps an adjacent enemy piece onto the empty square directly beyond and removes it; capturing is compulsory, and a capturing piece continues with further jumps as long as it can; a man reaching the farthest row becomes a king; and a player with no legal move loses. No draw rule bounds the length of play, so a play may be infinite; such a play is a win for neither player. A position is an arbitrary placement of men and kings of both colours with a player to move. Then (i) deciding, given $N$ and a position, whether a specified player can force a win (win after finitely many moves against every play of the opponent) is $\mathrm{EXPTIME}$-complete, and (ii) the problem of determining a best move in a given position is also complete in exponential time. Consequently any algorithm solving (i) takes, on some positions, time growing exponentially in a power of $N$.

## Expansion

Membership: a position is a placement of at most five kinds of contents (empty, two kinds of men, two kinds of kings) on the dark squares together with the player to move, so there are at most $2 \cdot 5^{N^2}$ positions. Since play can cycle (kings move back and forth), the winning region of a player is the least fixed point (attractor) of the controllable-predecessor operator: a position where that player moves is added if some legal move, including a complete compulsory jump sequence, reaches a position already in the set or leaves the opponent without a legal move, and a position where the opponent moves is added if every legal move of the opponent reaches a position already in the set, a position where the opponent has no legal move being added at once. The iteration stops after at most exponentially many rounds. Hardness is proved by a reduction from Stockmeyer and Chandra's exponential-time-complete Boolean formula games to checkers positions in which forced capture sequences simulate the moves of the formula game; the time lower bound then follows from the time hierarchy theorem as for the other $\mathrm{EXPTIME}$-complete games.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal rule set for $N \times N$ checkers, including compulsory and multiple jumps, crowning and the loss condition for a player without moves.
- Reachability games on finite graphs and the attractor characterization of winning regions in games with cycles.
- The $\mathrm{EXPTIME}$-complete formula game used by the source and the checkers gadgets that simulate it.
- A deterministic time hierarchy theorem and the polynomial size bound of the reduction.

## Depends on

- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)

## Proof depends on

- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)
- [Exponential-time membership](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/in-exptime.md)

## Sources

- J. M. Robson, "N by N checkers is Exptime complete", *SIAM Journal on Computing* 13(2), 1984, 252–267, [https://doi.org/10.1137/0213018](https://doi.org/10.1137/0213018) (main results, stated in the abstract: the forced-win and best-move problems are complete in exponential time).
- Erik D. Demaine and Robert A. Hearn, "Playing games with algorithms: algorithmic combinatorial game theory", in *Games of No Chance 3*, Mathematical Sciences Research Institute Publications 56, Cambridge University Press, 2009, 3–56, [https://library.slmath.org/books/Book56/files/10demaine.pdf](https://library.slmath.org/books/Book56/files/10demaine.pdf) (Section 4.4: without a polynomial bound on the number of moves between jumps, checkers is $\mathrm{EXPTIME}$-complete, whereas with such a bound the problem is in $\mathrm{PSPACE}$).
