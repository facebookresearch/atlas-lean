# Houdini inference of conjunctive loop invariants

Given a finite set of candidate predicates and exact initiation and preservation checks for a loop, Houdini returns the greatest subset whose conjunction is inductive. Greatest means inclusion of candidates, not all invariants expressible in the assertion language.

## Idea

Suppose a loop starts with Boolean variables `x` and `y` both true and swaps them in its body. Testing `x` alone for preservation fails at `(true, false)`; testing `y` alone fails at `(false, true)`. Testing them together succeeds: swapping `(true, true)` leaves both true. Houdini checks each candidate under the whole active conjunction, then repeats after removing refuted candidates because the starting hypothesis has become weaker.

## Statements

- [Houdini returns the greatest inductive subset of its candidates](largest-subset.md)
- [Inductiveness of a candidate conjunction](candidate-conjunction.md)
- [Eliminating refuted candidates](elimination.md)
