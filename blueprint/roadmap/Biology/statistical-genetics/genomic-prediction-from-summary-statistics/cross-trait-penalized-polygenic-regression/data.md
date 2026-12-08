# Data

Data for `K` individual-level traits and `M` summary-only traits, all sharing `P` SNPs:
for each individual-level trait `k`, a positive sample size `n k`, an `n k × P` genotype
matrix `design k`, responses `response k` and a fixed intercept `intercept k`; fixed
summary effects `summary m j`; SNP-specific weights `individualWeight j k k'` between
individual-level traits, of which only the entries with `k < k'` are used, and
`summaryWeight k m j` between individual-level trait `k` and summary trait `m`. The index
`primary` marks the primary trait and forces `K > 0`.
