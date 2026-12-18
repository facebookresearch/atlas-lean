# Sweep-line key

The key of segment `i` is `toLex ((S i).score, toLex ((S i).start, i))`,
compared lexicographically by score, then by start, then by index.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>.
