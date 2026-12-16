# Number of gaps in the target

For read length `a` (as a fraction of the target genome),
labels `b` and starting points `x`, `targetGapCount a b x` is the number of target reads that are
followed by a gap among the target reads (`IsGapAfter a (targetReads b) x i`), the count of gaps
of the target's coverage used by Stevens' theorem. With no target read it is `0`.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.1, Theorem 1 (the number `B` of sequence gaps in the target species' composite genome).
