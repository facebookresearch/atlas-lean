# Length generating functions of accepted words

Take a finite automaton with initial state $q$ and accepting set $A$. Each transition reads one letter. Give letter $a$ weight $w_a\ge0$, let $\ell(e)$ denote the letter on transition $e$, and put $G_{ij}=\sum_{e:i\to j}w_{\ell(e)}$, with one summand per transition. The length series of accepting runs, with the letter weights multiplied along each run, is

$$\sum_{j\in A}[(I-zG)^{-1}]_{qj}.$$

It is the weighted length series of distinct accepted words if the automaton is deterministic or has at most one accepting run per word. With unit weights this gives a rational length series for a regular language. Its constant coefficient is $1$ if $q\in A$ and $0$ otherwise.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)
- [Language accepted from a DFA state](../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/from-state.md)

## Proof depends on

- [Walk length generating functions](walk-length-resolvent.md)
- [Weighted automata over a semiring](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md)
- [Linear representations of recognizable series](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/linear-representations-of-recognizable-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [Definition I.11 and Proposition I.3 with proof, pp. 56–58; §V.5.1, automata reduction, pp. 339–340 and Proposition V.6(i), pp. 337–338; §V.5.2, Note V.38, p. 349](https://ac.cs.princeton.edu/home/AC.pdf).
