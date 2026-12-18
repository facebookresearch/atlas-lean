# Hales–Jewett theorem

For any finite alphabet $A$ and finite colour type $K$, there is a finite coordinate type $I$ in Lean’s lowest type universe such that every colouring $A^I\to K$ has a combinatorial line of one colour. A line fixes letters in some coordinates and fills the remaining, nonempty set of coordinates with a single common letter ranging over $A$; all resulting words have the same colour.

## Idea

A line varies one choice even when it has many variable positions. On a two-letter alphabet, changing all of those positions together gives two words that must match in colour somewhere in a large enough word space.

## Statements

- [A monochromatic line in a finite word space](a-monochromatic-line-in-a-finite-word-space.md) (`Combinatorics.Line.exists_mono_in_high_dimension`)
