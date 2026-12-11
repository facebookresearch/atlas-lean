# Every window contains the guaranteed number of fragments

For `2 ≤ l₀`, every window of
length `L` contains at least `⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋` fragments of length `l₀ / 2`, whatever
its start `a`, where `l₀ / 2` is the integer division `⌊l₀ / 2⌋` and the subtraction is
natural-number subtraction.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, first statement, and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
