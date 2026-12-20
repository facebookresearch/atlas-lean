# The exact suffix class in a fixed queue population has a binomial count

Fix the sign of the final run and its positive length. Reserve that run and its
opposite predecessor tag. Among merges with the resulting total populations, the
outputs ending in this pattern are exactly the unconstrained merges of the remaining
two populations followed by that suffix. Each of their fair-tape fibers has the same
size, two raised to the final-run length.

## Sources

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft, §7.1, fair probabilistic branches, p. 116, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies fair branches. The end-run spectrum is local. Proved here.
