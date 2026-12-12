# Windows of consecutive amplicons agree

For an overlapping set of `m` amplicons, `i + 1 <
m`, and a word `h` whose windows at `A i` and `A (i + 1)` are reads of these amplicons, the
suffix of the first window of length `overlapLength A i` is the prefix of the second of that
length.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (reads of one quasispecies are consistent over their overlaps).
