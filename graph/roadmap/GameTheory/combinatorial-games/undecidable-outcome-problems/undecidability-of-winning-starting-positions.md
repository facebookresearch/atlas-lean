# Winning positions of rewrite games in a regular language are undecidable

No algorithm decides, given a strongly terminating rewrite game and a regular language of starting positions, whether the language contains a position that is a win for the player to move, even when the language is star-free.

**Theorem (Duchêne, Marsault, Parreau and Rigo).** The following problem is undecidable. Input: a [strongly terminating](strongly-terminating.md) [rewrite game](rewrite-games.md) $G$, given by its finite alphabet and finite rule set, and a regular language $L$ of starting positions, given by a finite automaton. Question: does $L$ contain an N-position of $G$, that is, a word that is not a [P-position](../sprague-grundy-theorem/is-p.md)? The problem stays undecidable when $L$ is restricted to [star-free](../../../TheoryOfComputation/regular-languages/syntactic-monoids/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) languages.

For a single strongly terminating game and a single word the outcome is computable, by exhaustive search of the finite game tree; the undecidability comes from the infinite language of starting positions. The source conjectures that it is also undecidable whether the set of winning positions of a strongly terminating game is a regular language.

## Depends on

- [Rewrite games](rewrite-games.md)
- [Strongly terminating](strongly-terminating.md)
- [P-positions](../sprague-grundy-theorem/is-p.md)
- [Star-free languages](../../../TheoryOfComputation/regular-languages/syntactic-monoids/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof sketch

The source reduces the halting problem of a deterministic Turing machine on the empty word, which it
cites as undecidable. Given a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md) $T$, take
[its rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and language $L_T$, a strongly terminating game and a star-free
language. If $T$ halts on the empty word with $q_0$ not a halting state, then $L_T$ contains a win
for the first player; conversely, such a win makes $T$ halt on the empty word. A machine whose
initial state is a halting state halts at once. An algorithm for the problem would therefore decide
whether a machine halts on the empty word.

## Proof depends on

- [The rewrite game of a Turing machine is strongly terminating](rewrite-game-of-a-turing-machine-is-strongly-terminating.md)
- [A winning start makes the machine halt](a-winning-start-makes-the-machine-halt.md)
- [A machine that halts has a winning start](a-halting-machine-has-a-winning-start.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Problem 23 and Theorem 24 in Section 5, the proof of Theorem 24 after Corollary 33, and Problem 34 and Conjecture 35 closing Section 5.
