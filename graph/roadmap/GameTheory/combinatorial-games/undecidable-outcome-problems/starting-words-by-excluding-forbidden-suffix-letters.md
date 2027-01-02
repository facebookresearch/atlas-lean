# Starting words by excluding forbidden suffix letters

Let $T$ be a deterministic Turing machine with a left end marker. In its finite game alphabet $A_T$, let $\natural$ be the marker, $\lhd_A$ the left-pointing head for player $A$, $q_0$ the initial state, $\#$ the padding letter and $\beta$ the blank. Write $[c]$ for the language consisting of the one-letter word $c$, use juxtaposition for language concatenation, and take every complement relative to all finite words on $A_T$.

Put $U=\overline{\varnothing}$ and $F=\bigcup_{c\in A_T\setminus\{\#,\beta\}}[c]$. Then the starting language is

$$
L_T=[\natural][\lhd_A][q_0] \,\overline{U F U}.
$$

In particular $L_T$ is star-free. The complement applies only to the suffix language and allows the empty suffix.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Star-free languages](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)

## Proof depends on

- A word contains a specified letter if and only if it factors as a prefix, that one letter and a suffix. Either surrounding word may be empty.
- A finite union uses only binary union and the empty language.

## Expansion

Check the starting prefix and the two permitted suffix letters against the source. Test the prefix by itself as well as a word with a forbidden letter after it.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, DOI 10.23638/DMTCS-22-4-5, for the construction.
