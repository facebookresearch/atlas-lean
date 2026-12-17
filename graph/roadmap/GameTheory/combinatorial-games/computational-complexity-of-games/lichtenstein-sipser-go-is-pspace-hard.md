# Lichtenstein–Sipser: Go is PSPACE-hard

Deciding the winner of an arbitrary Go position on an $n \times n$ board, under a rule set without the ko rule and with territory scoring, is PSPACE-hard; the proof reduces planar generalized geography to Go positions whose outcome hinges on capturing one large group.

**Theorem (Lichtenstein and Sipser, 1980).** Consider the following rules of Go on an $n \times n$ board, which the source takes as a subset of the actual rules. Black and White alternately either pass or place a stone of their own colour on a vacant point; the game ends when both players pass. A group is a maximal connected set of stones of one colour; after a move by one player, the opponent's groups with no adjacent vacant point are removed, and then the mover's own such groups. At the end, dead stones (those that can ultimately be surrounded whatever the defender does) are removed; a vacant point surrounded only by White stones and the board edge is White territory, and similarly for Black; a player's score is its territory minus the number of its stones captured during the game, with no komi, and a player wins if its score is strictly higher; a play that never ends is a win for neither player. The ko rule and any other rule depending on the history of play are not part of these rules. A position is an arbitrary assignment of Black stones, White stones and vacant points to the board, with a designated player to move. The problem of deciding, given $n$ and a position, whether Black has a strategy that, against every play of White, ends the game with Black's score strictly higher is $\mathrm{PSPACE}$-hard under polynomial-time reductions.

## Expansion

The reduction runs through generalized geography: two players alternately place a marker on an unmarked vertex of a directed graph reachable by an arc from the last marked vertex, starting from a distinguished vertex, and the first player unable to move loses. Geography is $\mathrm{PSPACE}$-complete by a reduction from quantified Boolean formulas, and it remains so on planar bipartite graphs of maximum degree $3$, by a crossover gadget that preserves the winner. Given such a planar geography instance, the source builds a Go position with a large region of guaranteed White territory and an even larger White group that is surrounded except for one breach; the group is so large that Black wins if and only if Black captures it. The breach leads into pipes and junctions laid out along the geography graph: arcs become pipes, choice vertices of either player, join vertices and test vertices become junctions, and trivial vertices, used in geography only to pass the initiative, become pipes; White moves first. Under correct play the moves trace a sequence of geography arcs, and a player who deviates loses within a few moves; Black has a winning strategy exactly when the existential geography player does. No ko situation arises in the construction.

Key unstated prerequisites needed before this node is ready for formalization:

- The $\mathrm{PSPACE}$-completeness of generalized geography and of its restriction to planar bipartite graphs of maximum degree $3$.
- A formal model of the source's Go rules (captures, passing, termination, territory and the treatment of dead stones) on positions with a player to move.
- The pipe and junction gadgets and the propositions showing that deviations from simulating geography lose.
- The transfer from geography's normal-play winning condition to the score comparison, through the decisive large White group.

## Depends on

- [Geography is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/generalized-geography/geography-pspace-complete.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Geography is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/generalized-geography/geography-pspace-complete.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [TQBF is PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Sources

- David Lichtenstein and Michael Sipser, "GO is polynomial-space hard", *Journal of the ACM* 27(2), 1980, 393–401, [https://doi.org/10.1145/322186.322201](https://doi.org/10.1145/322186.322201) (Section 3, Definition 3 and Theorem 2 for generalized geography; Section 4, Theorem 3 and its corollary for planar bipartite graphs of maximum degree $3$; Section 5 for the rules of Go used; Section 6 for the construction and Propositions 2 to 8).
