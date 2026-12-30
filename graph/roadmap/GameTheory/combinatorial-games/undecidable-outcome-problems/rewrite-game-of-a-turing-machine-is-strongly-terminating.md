# The rewrite game of a Turing machine is strongly terminating and its starting language is star-free

Let $T$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$ over the alphabet $A_T$. Then $G_T$ is [strongly terminating](strongly-terminating.md): every rule of $G_T$ shortens the word it rewrites. And $L_T$ is a [star-free language](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) over $A_T$, hence a [regular language](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md).

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Strongly Terminating](strongly-terminating.md)
- [Star-free languages](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Star-free languages are regular](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-regular.md)
- [Lengths of the shift, transition and halting rules](lengths-of-shift-transition-and-halting-rules.md)
- [Starting words by excluding forbidden suffix letters](starting-words-by-excluding-forbidden-suffix-letters.md)
- [Length Decreasing](length-decreasing.md) is the rule-list condition, and [Of Length Decreasing](of-length-decreasing.md) gives termination from it.

## Expansion

Check the alphabet and rule conventions against the source. Apply the length table to every rule, not just those reached from a starting word. For the language, exclude forbidden letters only after the three-letter prefix and apply regularity of star-free languages.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.1, the alphabet (1), the reductions (2) to (11) and the language (12), pp. 15–16, which supply the construction, and the sentence after (12), p. 16, which states the result without proof. The proof is derived here.
