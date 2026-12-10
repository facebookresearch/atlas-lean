# Score of a merged segment

For identity estimates `ident k` of the hits of the fragments
`k = i, …, j` of length `h`, the score of the merged segment is the mean identity estimate times
the total length `(j - i + 1) h` of these fragments.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>.
