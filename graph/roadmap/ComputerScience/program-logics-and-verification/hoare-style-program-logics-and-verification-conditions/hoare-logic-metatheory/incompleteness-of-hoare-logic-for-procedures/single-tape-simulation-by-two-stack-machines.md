# Single-tape simulation by two-stack machines

Let $M$ be a deterministic machine with a finite state set $Q$, a start state and a
bi-infinite tape over a finite alphabet $\Gamma$ with blank $B$. The state and scanned
letter determine either a halt or a new state and one action: write a letter without moving,
or move one cell left or right without writing. On input $w$ the head starts at the first
cell of $w$, which extends to the right; all other cells are blank. The empty input gives an
all-blank tape.

From this finite table one can effectively construct a [two-stack machine](two-stack-machines.md)
with alphabet $\Gamma$, labels $Q$ and a register holding one letter or an empty value. It
uses the same input word. Each source transition takes exactly one tree execution, with at
most three stack operations (push, peek or pop). At the start and after each such transition,
the label is the source state, the register is empty, and the stacks represent the tape as
follows, counting from depth zero at the top:

- At depth $i \ge 0$, $R$ gives the cell $i$ places to the right of the head, including the
  scanned cell at $i=0$.
- At depth $i \ge 0$, $L$ gives the cell $i+1$ places to the left of the head.

A missing entry represents $B$ on either side. At a source halt, one further tree execution
halts the simulator with both stacks unchanged. Thus the simulator halts exactly on the
words on which $M$ halts.

## Depends on

- [Two-stack machines](two-stack-machines.md)
- [Halting of a single-tape machine](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

None.

## Expansion

State the one-step correspondence for arbitrary finite representatives of the tape halves,
including trailing blanks, and the stack-access bound for each branch of the compiled tree.

## Sources

- B. Geitz, Other Automata, Oberlin College, CSCI 383 class notes, April 10, 2017, slides 2–4, second theorem on slide 3 and its proof (simulation of a Turing machine by a two-stack pushdown automaton).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Turing.TM0.Machine`,
  `Turing.TM0.step` and `Turing.TM0.init` in `PostTuringMachine.lean`, `Turing.Tape.mk₂`,
  `Turing.Tape.move` and `Turing.Tape.write` in `Tape.lean`, both under
  `Mathlib/Computability/TuringMachine/`, for the tape conventions. The one-step simulation
  with the stated register and stack-access bounds is derived here.
