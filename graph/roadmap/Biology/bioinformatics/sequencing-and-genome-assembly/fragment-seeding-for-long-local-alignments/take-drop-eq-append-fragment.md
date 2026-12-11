# A contained fragment is a block of the window

If the `t`-th fragment of length `h` lies
inside the window of length `L` at `a`, then the window `W = Q[a..a + L - 1]` is the
concatenation of its first `t h - a` letters, the fragment and its letters from position
`t h - a + h` on.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
