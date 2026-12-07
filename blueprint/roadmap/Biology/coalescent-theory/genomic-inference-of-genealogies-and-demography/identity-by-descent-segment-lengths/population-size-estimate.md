# IBD population size estimate

From the observed fraction `p̂` of the genome shared through
segments longer than `u` cM, the estimate `N̂_e = 50 * (1 - p̂ + √(1 - p̂)) / (u * p̂)` of the
constant haploid population size (Palamara et al. 2012, equation (20)). Lean's conventions
`√x = 0` for `x < 0` and `x / 0 = 0` apply.
