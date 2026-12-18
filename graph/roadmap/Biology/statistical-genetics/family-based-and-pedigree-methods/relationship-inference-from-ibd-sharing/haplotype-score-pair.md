# IBD haplotype scores

Given the finite shared IBD segments inferred from phased genotypes,
with IBD2 regions masked, supply the two scores in `[1/2, 1]`. Both individuals use the same
nonnegative genetic lengths, with positive total, and the same chromosome map to the 22
autosomes, and separate binary haplotype maps. Each score equals `haplotypeScore`: the sum over
chromosomes of the maximum of the two shared haplotype lengths, divided by the total shared
length. The maximum is taken separately on each chromosome because labels are not coordinated
between chromosomes.

For either individual, if the positive-length shared segments occupy one haplotype on each
chromosome, its score is `1`. When both haplotypes contribute positive shared length on some
chromosome, its score is below `1`.

## Sources

- C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring pedigrees in endogamous populations", *Genetics* (2025), https://doi.org/10.1093/genetics/iyaf094, equations (1) and (2), section "Haplotype score classifier".
