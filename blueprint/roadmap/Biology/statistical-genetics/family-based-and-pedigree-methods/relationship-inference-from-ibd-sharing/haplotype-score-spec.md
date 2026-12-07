# IBD haplotype score and its single-haplotype criterion

For finitely many shared IBD
segments from phased genotypes with IBD2 masked, nonnegative genetic lengths and positive total
shared length, the score lies in `[1/2, 1]`. It equals `1` exactly when, on every chromosome,
one haplotype's shared length is zero; it is below `1` exactly when some chromosome has positive
shared length on both haplotypes. The positivity hypothesis excludes an undefined normalization.

Under error-free phasing the source expects half-siblings to satisfy the single-haplotype
condition for each member, so both scores are `1`. The younger member of a grandparent–grandchild
or avuncular pair also satisfies it. The older member has score below `1` when both haplotypes
contribute on a chromosome, but has score `1` if each chromosome's shared IBD occupies a single
haplotype. Apply the statement
to the two individuals' separate label maps on the same segments, chromosomes and lengths.

These are deterministic conditions, not a pedigree probability model: relationship classification
and generation orientation are tendencies, not certainties. The source's reported orientation
accuracy above 98% for grandparent–grandchild and avuncular pairs in the Himba, and errors mostly
at near-zero score differences, are empirical observations.

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094. The score is defined in equations (1) and (2), section "Haplotype score classifier"; the range and the criterion follow from that definition.
