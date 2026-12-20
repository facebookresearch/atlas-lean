# The unlabeled histogram itself contains exactly the information in the match moments

Group permutations by their match total. The moment of order $k$ has coefficient one
at a total of $k$ and zero below $k$. Descending through the totals therefore recovers
each histogram entry, including the zero-match count.

## Sources

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft, §7.1, finite probabilistic computation paths, p. 116, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite uniform choices. The histogram equivalence is local. Proved here.
