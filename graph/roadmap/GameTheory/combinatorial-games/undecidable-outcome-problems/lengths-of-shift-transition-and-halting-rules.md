# Lengths of the shift, transition and halting rules

Let $T$ be a deterministic Turing machine with a left end marker and let $u\to v$ be any rule in its rewrite game $G_T$. Count each state, tape symbol, padding symbol and head symbol as one letter. The following are the lengths of the two sides, in either direction of movement:

| Rule family | $\lvert u\rvert$ | $\lvert v\rvert$ | Decrease |
| --- | ---: | ---: | ---: |
| Shift with an $A$ head on the left side of the rule | 6 | 5 | 1 |
| Shift with a $B$ head on the left side of the rule | 3 | 2 | 1 |
| Transition to a nonhalting state | 7 | 6 | 1 |
| Transition to a halting state | 3 | 1 | 2 |

For arbitrary words $x,y$ over the game alphabet, the step $xuy\to xvy$ has the same decrease. In particular a play from a word of length $N$ with $s$ moves, $h$ of them halting rules, ends at length $N-s-h$, whether or not the last position is final.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [One-step rewriting](../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md) permits arbitrary left and right contexts.

## Proof depends on

- Word length is additive under concatenation, and a single letter has length one.
- Induction on the number of steps sums the decreases of successive moves.

## Expansion

Check the rule families against the source. Count padding separately from the head and state letters, including the short shift with a $B$ head. Do not assume the word is a valid machine configuration.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, DOI 10.23638/DMTCS-22-4-5, for the construction.
