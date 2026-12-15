# Increasing enumeration of integers

`sortAsc n R` lists `R` by repeatedly taking the
smallest remaining element and erasing it, at most `n` times, starting with `R`. It is a
bounded-length form of `Finset.sort` that `decide` can evaluate; for `R.card ≤ n` it equals
`R.sort (· ≤ ·)` (`sortAsc_eq_sort`).

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3 (the sweep line moving from left to right), <https://doi.org/10.1093/bioinformatics/bty597>.
