# Theorem 1, charged form: the tree operations of the sweep cost `O(n log n)`

For a finite
linearly ordered index type with `n` segments, charging each insertion, deletion and walk visit
of `sweep S` the amount `Nat.log 2 n + 1`, the total cost is at most
`5 * n * (Nat.log 2 n + 1)`. Sorting the event coordinates is not charged.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Theorem 1, <https://doi.org/10.1093/bioinformatics/bty597>.
