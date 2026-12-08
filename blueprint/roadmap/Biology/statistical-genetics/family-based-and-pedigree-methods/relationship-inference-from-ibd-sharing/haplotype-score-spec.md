# IBD haplotype score and its single-haplotype criterion

For finitely many shared IBD
segments from phased genotypes with IBD2 masked, nonnegative genetic lengths and positive total
shared length, the score lies in `[1/2, 1]`. It equals `1` exactly when, on every chromosome,
one haplotype's shared length is zero; it is below `1` exactly when some chromosome has positive
shared length on both haplotypes.

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094. The score is defined in equations (1) and (2), section "Haplotype score classifier"; the range and the criterion follow from that definition.
