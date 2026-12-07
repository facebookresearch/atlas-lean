# Fragments contained in a window

For a fragment length `h`, a start `a` and a length `L`,
the set of indices `t` of the fragments that lie inside the window of the positions
`a, …, a + L - 1`: those with `a ≤ t h` and `t h + h ≤ a + L`. The indices are searched below
`a + L + 1`, which contains every such index when `h > 0`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
