# Tree deciding the all-good problem

A tree of order `d` on `3 * n` real coordinates
decides the all-good problem when, for all integer starts `b`, stops `e` and scores `w` with
`b i ≤ e i`, its answer on `segmentInput b e w` is yes exactly when no segment of
`segmentsOf b e w h` is redundant.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Theorem 2, <https://doi.org/10.1093/bioinformatics/bty597>.
