# Decreasing-key enumeration

`byKeyDesc S n C` lists `C` by repeatedly taking the
key-maximal remaining element and erasing it, at most `n` times, starting with `C`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3 (traversal in decreasing order from the maximum), <https://doi.org/10.1093/bioinformatics/bty597>.
