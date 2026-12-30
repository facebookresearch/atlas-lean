# Winning positions of rewrite games in a regular language are undecidable

No algorithm decides, given a strongly terminating rewrite game and a regular language of starting positions, whether the language contains a position that is a win for the player to move, even when the language is star-free.

**Theorem (Duchêne, Marsault, Parreau and Rigo).** Encode the pairs $(G, \mathcal A)$ of a [strongly terminating](strongly-terminating.md) [rewrite game](rewrite-games.md) $G$, given by a finite alphabet of natural numbers and a finite list of rules each of which shortens the word, and a deterministic automaton $\mathcal A$ with finitely many states over the same alphabet, as on [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md), as natural numbers by a primitive recursive encoding with primitive recursive decoding. It is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether the accepted language $L(\mathcal A)$ of $\mathcal A$, a [regular language](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) of starting positions, contains an [N-position](is-n.md) of $G$, that is, a word that is not a [P-position](is-p.md). Nor is it decidable whether $L(\mathcal A)$ is [star-free](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) and contains an N-position of $G$.

The page assumes this encoding of pairs, and reads the source's restriction to star-free languages as the second question, whether the language is star-free and contains an N-position.

## Remarks

The source's claims beyond the statement above. For a single strongly terminating game and a single word the outcome is computable, by exhaustive search of the finite game tree, even though such a search can need time exponential in the length of the word (§5, the paragraph after Definition 22, p. 14). The source conjectures that it is also undecidable whether the set of winning positions of a strongly terminating game is a regular language (Problem 34 and Conjecture 35, §5.4, p. 18).

## Depends on

- [Rewrite games](rewrite-games.md)
- [Strongly Terminating](strongly-terminating.md)
- [Is N](is-n.md)
- [Is P](is-p.md)
- [Star-free languages](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)
- [Halting on the empty word is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word-is-undecidable.md)
- [Winning starting positions of the game of a Turing machine reduce to winning positions in a star-free language](winning-starting-positions-reduce-to-winning-positions.md)
- [A winning starting position of the game of a Turing machine makes the machine halt](a-winning-starting-position-makes-the-machine-halt.md)
- [A Turing machine with a non-halting initial state that halts on the empty word has a winning starting position](a-halting-machine-has-a-winning-starting-position.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidable predicates are closed under disjunction](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/or-3.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5, Definition 22, the paragraph after it, Problem 23 and Theorem 24, p. 14; §5.3, Corollary 30, p. 17; §5.4, Corollary 33 and the paragraph after it, Problem 34 and Conjecture 35, p. 18.
