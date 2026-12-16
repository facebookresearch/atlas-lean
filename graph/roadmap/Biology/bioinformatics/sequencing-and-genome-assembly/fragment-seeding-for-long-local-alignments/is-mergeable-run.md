# Mergeable run of fragment hits

Let fragment `k` be hit at the reference begin position
`pos k`. The hits of the consecutive fragments `i, …, j` are merged into one local alignment
segment, whose boundaries are the first and the last hit, when `pos i ≤ pos (i + 1) ≤ … ≤ pos j`
and consecutive begin positions differ by at most `l₀`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>.
