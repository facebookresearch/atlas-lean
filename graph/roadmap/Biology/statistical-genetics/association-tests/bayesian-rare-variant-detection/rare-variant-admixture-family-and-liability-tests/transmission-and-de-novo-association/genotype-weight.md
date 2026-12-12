# Genotype Weight

Hardy–Weinberg weights by carrier status: `genotypeWeight q false = (1 - q) ^ 2` for a
non-carrier and `genotypeWeight q true = 2 * q * (1 - q)` for a heterozygous carrier, both in
`ℝ`. Homozygous carriers are omitted.
