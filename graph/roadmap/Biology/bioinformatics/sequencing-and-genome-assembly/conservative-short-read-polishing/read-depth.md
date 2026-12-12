# Fractional depth contributed by a read

A read with `a` alignments `r` adds `1 / a` to the
depth of assembly position `x` for each of its alignments that keeps an entry at `x` after
trimming (`ReadAlignment.pileupEntry`).

## Sources

- Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and Supplementary Figures S1 (B) (the read depth of the trimmed alignments) and S3 (each alignment contributes `1 / n` depth, `n` the number of alignments of the read).
