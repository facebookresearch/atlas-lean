# Pileup entry of an alignment

The entry that the alignment `A` contributes to the pileup at
assembly position `x`: for `start ≤ x`, the entry with index `x - start` of its end-trimmed entries,
if there is one; none otherwise.

## Sources

- Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" and Supplementary Figure S2 (the pileup is built from the trimmed alignments).
