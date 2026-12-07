# Each contained fragment aligns end to end within the alignment

If an alignment `A`
aligns the window `Q[a..a + L - 1]` to a sequence `Y`, and the `t`-th fragment of length `h` lies
inside the window, then `A` is the concatenation of three blocks of consecutive columns whose
middle block aligns the whole fragment to the letters of `Y` it contains, and these letters form
an infix of `Y`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, first statement, and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
