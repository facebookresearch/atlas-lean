# Acceptance by a machine with a right-infinite tape

A deterministic one-tape Turing machine $M$ has a finite state set with a start state and distinct accepting and rejecting states, a finite input alphabet, and a finite tape alphabet containing the input alphabet and a blank symbol not in the input alphabet. Its cells are indexed by $0,1,2,\ldots$. On a finite input word $w$, the head starts at cell $0$ in the start state, with $w$ written from cell $0$ onward and every remaining cell blank.

In a nonhalting state the scanned symbol and state determine the new state, the symbol written, and a move left or right. A left move at cell $0$ leaves the head at cell $0$. Entering the accepting or rejecting state ends the computation. The machine **accepts** $w$ if its run enters the accepting state; neither rejection nor an infinite run is acceptance. It **decides** a language if it halts on every input and accepts exactly the words in that language.

## Depends on

None beyond the stated machine data.

## Proof depends on

None (definition).

## Sources

- Michael Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1, Definition 3.3 and the computation conventions following it. See also Sipser's [MIT 18.404J, Fall 2020, Lecture 5](https://ocw.mit.edu/courses/18-404j-theory-of-computation-fall-2020/resources/mit18_404f20_lec5-1/), slides 8–11.
- Chris Pollett, [“Equivalents of Turing Machine Variants”](https://www.cs.sjsu.edu/faculty/pollett/154.1.20s/Lec20200415.html), CS154, April 15, 2020, “Semi-infinite tape” (the left-end convention).
