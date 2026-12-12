# Guaranteed number of contained fragments

For a minimum length `l₀` and a window length
`L ≥ l₀`, the source guarantees `⌊(L - l₀ / 2 + 1) / (l₀ / 2)⌋` fragments of length `l₀ / 2` inside
every window of length `L`. The definition writes this number as `⌊(L + 1 - l₀ / 2) / (l₀ / 2)⌋`
with natural-number division and subtraction, so that it is `0` for every `L < l₀ / 2`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>.
