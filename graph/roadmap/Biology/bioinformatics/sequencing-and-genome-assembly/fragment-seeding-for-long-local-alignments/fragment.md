# Query fragment

For a query `Q`, a fragment length `h` and an index `t`, the `t`-th
fragment of the split of `Q` into consecutive non-overlapping pieces of length `h` is the block
`Q[t h .. t h + h - 1]` of the letters at the positions `t h, …, t h + h - 1` (`0`-based); it is
shorter, possibly empty, when `Q` ends before position `t h + h - 1`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>.
