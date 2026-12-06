# Meiosis Weight

The weight of one meiosis outcome along `n + 1` loci: the transmitted haplotype is
uniform at the first locus and then switches between the parent's two haplotypes
independently at each gap `l` with probability `r l` (Haldane-type independent
recombination between adjacent loci). It is the path weight `pathWeight` with initial weight
`1 / 2` and step weight `1 - r l` for staying and `r l` for switching at gap `l`.
