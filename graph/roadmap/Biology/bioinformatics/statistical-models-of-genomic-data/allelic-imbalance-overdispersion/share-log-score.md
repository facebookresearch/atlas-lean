# Share Log Score

The second-pass score of candidate `a` after the first allele `w`: the log prior of `a`,
plus, over the read pairs, the weighted `baseLog` and the log insert frequency of each pair
aligned to `a`, and the log Q93 fallback `unalignedPenalty` of each pair that does not align.
Only the base-quality log term is weighted.

## Sources

- Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
