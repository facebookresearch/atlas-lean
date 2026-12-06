# Houdini inference of conjunctive loop invariants

Given a finite set of candidate predicates and exact initiation and preservation checks for a loop, Houdini returns the greatest subset whose conjunction is inductive. Greatest means inclusion of candidates, not all invariants expressible in the assertion language.

## Idea

Checking each guess in isolation can lose a valid pair: one conjunct may need the other for its preservation proof. Houdini starts with their conjunction, removes candidates refuted even under that strong hypothesis, and checks again because the hypothesis is now weaker.

## Statements

- [Houdini returns the greatest inductive subset of its candidates](largest-subset.md)
- [Inductiveness of a candidate conjunction](candidate-conjunction.md)
- [Eliminating refuted candidates](elimination.md)
