# Polygenic score

For real weights `β j` and a genotype `x j : Bool × Bool` at each of `M`
loci `j`, the weighted allele count `∑_j β_j * alleleCount (x j)`. Weiner et al. (2017, Online
Methods, "Polygenic Risk Scoring") compute the polygenic risk score of an individual as the
product of the effect size at each marker and the individual's count of reference alleles at it,
`0`, `1` or `2`, summed over the markers.
