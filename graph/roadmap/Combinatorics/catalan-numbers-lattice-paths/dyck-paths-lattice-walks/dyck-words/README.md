# Dyck words

A Dyck word is a finite list of up and down steps with equally many of each, in which every initial segment contains at least as many up steps as down steps. The empty list is a Dyck word: its only prefix is empty, with zero steps in either direction.

## Idea

Starting at height zero, add one on an up step and subtract one on a down step. The prefix condition prevents the walk from going underground, while the total count brings it back to zero.

## Statements

- [Balanced words with nonnegative prefixes](balanced-words-with-nonnegative-prefixes.md) (`DyckWord`)
