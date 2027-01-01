# Winning starting positions of the game of a Turing machine reduce to winning positions in a star-free language

Encode the [deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, and the pairs $(G, \mathcal A)$ of a [strongly terminating](strongly-terminating.md) [rewrite game](rewrite-games.md) $G$, given by a finite alphabet of natural numbers and a finite list of rules each of which shortens the word, and a deterministic automaton $\mathcal A$ with finitely many states over the same alphabet, as on [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md), as natural numbers by primitive recursive encodings with primitive recursive decodings. Let $W$ be the set of those pairs such that the accepted language $L(\mathcal A)$ of $\mathcal A$ contains an [N-position](is-n.md) of $G$, and let $W_{\mathrm{sf}}$ be the set of those pairs such that $L(\mathcal A)$ is [star-free](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) and contains an N-position of $G$. Then the set of machines $T$ whose starting language $L_T$ contains an N-position of their [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ is [many-one reducible](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $W$ and to $W_{\mathrm{sf}}$, by one computable map that sends $T$ to the game $G_T$ with its alphabet renamed to natural numbers and to an automaton whose accepted language is $L_T$ with its letters renamed in the same way.

The page assumes the encodings of machines, games and automata.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Rewrite games](rewrite-games.md)
- [Strongly Terminating](strongly-terminating.md)
- [Is N](is-n.md)
- [Star-free languages](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The renamed game and automaton of a Turing machine are computable](renamed-game-and-automaton-of-a-turing-machine.md)
- [Renaming the alphabet of a rewrite game](renaming-the-alphabet-of-a-rewrite-game.md)
- [The rewrite game of a Turing machine is strongly terminating and its starting language is star-free](rewrite-game-of-a-turing-machine-is-strongly-terminating.md)
- [Many-one reduction by precomposition with a computable map](../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-mk.md)
- [Is P iff](is-p-iff.md)

## Expansion

The computability of the map from a machine to its renamed game and automaton, and the invariance of strong termination, star-freeness and N-positions under a renaming of the alphabet, have pages of their own, listed first under Proof depends on. No further steps need pages.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.1, the instance of Problem 23 built from the machine, pp. 15–16, which supplies the construction, and §5, the sentence after Theorem 24, p. 14, where the source reduces halting on the empty word through it. This reduction is derived here.
