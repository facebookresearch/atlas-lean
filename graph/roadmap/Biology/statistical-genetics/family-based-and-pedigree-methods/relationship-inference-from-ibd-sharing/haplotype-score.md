# Haplotype Score

Length-weighted IBD haplotype score for one individual in a pair: the sum over chromosomes
`c` of the larger of the two haplotype lengths on `c`, divided by the total length of the shared
segments (`0` when that total is `0`). The maximum is taken separately on each chromosome because
haplotype labels are not coordinated across chromosomes. Williams et al. define it for the 22
autosomes as `h_i(ij) = Σ_{c=1}^{22} max[Σ_{s∈S_c} l_s 1(i_s = 0), Σ_{s∈S_c} l_s 1(i_s = 1)] /
Σ_{s∈S} l_s` (equation (2)).

## Sources

- Williams et al., *Genetics* (2025), doi:10.1093/genetics/iyaf094, equations (1) and (2), section "Haplotype score classifier".
