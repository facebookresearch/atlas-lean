# Order Problem Solvable

The order problem for the finite family evaluated by `φ` is solvable when an algorithm
computes the exact order of every signed word. Mathlib's `orderOf` returns the least positive
exponent giving the identity, or `0` for infinite order; thus `0` encodes the page's `∞`.
When `φ` is surjective, its images of the free generators generate the group.
