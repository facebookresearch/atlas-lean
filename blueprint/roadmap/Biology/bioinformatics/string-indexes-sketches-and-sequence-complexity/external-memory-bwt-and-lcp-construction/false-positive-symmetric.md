# False-positive rate of the symmetric model

For `N` processed inserts, haploid genome
length `G`, read length `r`, library mean `μ`, standard deviation `s`, variant size `δ` and
zygosity `z`, `falsePositiveSymmetric N G r μ s δ z` is `1` minus `confidenceProbTwoTailed` at
the rate `coverRate N G (2r) μ s z`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 (`α = 1 - P(C)`) and Corollary 6; here `P(C)` is the full Poisson series `confidenceProbTwoTailed` over all `k ≥ 0`, as on the roadmap page, not truncated after the `N + 1` terms of Eq. (8) from `k = 0` (Methods, Numerical Methods).
