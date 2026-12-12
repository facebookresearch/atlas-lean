# Acceptance on a right-infinite tape is undecidable

Let $A_{\mathrm{TM}}$ be the language of encodings $\langle M,w\rangle$ of a deterministic single-tape Turing machine $M$ and a finite input word $w$ such that $M$ accepts $w$. The tape has cells indexed by the natural numbers, starts at cell $0$, and a move left from cell $0$ leaves the head there. There is no Turing machine that halts on every input and accepts exactly the words in $A_{\mathrm{TM}}$.

## Depends on

- [Acceptance by a machine with a right-infinite tape](right-infinite-tape-acceptance.md)

## Proof depends on

No separate theorem is required for the source's diagonal argument.

## Sources

- Michael Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1 (machine convention) and §4.2, Theorem 4.11. See also Sipser's [MIT 18.404J, Fall 2020, Lecture 8](https://ocw.mit.edu/courses/18-404j-theory-of-computation-fall-2020/resources/mit18_404f20_lec8-1/), slides 2 and 7 (the acceptance problem and its proof).
