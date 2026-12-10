# Active sets are constant on event ranges

For every index `j` of the increasing
enumeration of the event coordinates of `S` with `j + 1` also an index, every segment of `S`
covering a position `y` with `eventPoint S j ≤ y < eventPoint S (j + 1)` covers
`eventPoint S j`, and conversely: `active S y = active S (eventPoint S j)`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, proof of Lemma 1, <https://doi.org/10.1093/bioinformatics/bty597>.
