# Number of contained fragments

For a fragment length `h > 0`, the window of length `L` at
`a` contains `⌊(a + L) / h⌋ - ⌈a / h⌉` fragments (natural-number subtraction), where
`⌈a / h⌉ = ⌊(a + h - 1) / h⌋`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
