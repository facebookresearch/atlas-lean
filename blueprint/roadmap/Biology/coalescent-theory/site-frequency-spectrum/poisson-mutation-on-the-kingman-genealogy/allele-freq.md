# Allele Freq

The frequency `p_X(ℓ)` in `X` of the alternate allele at site `ℓ`, for the mutation counts
`n`: the mean over `x ∈ X` of the number of mutations at `ℓ` on the ancestral chromosomes from
which `x` inherits at `ℓ`, as a mutation is carried by exactly the samples that inherit from the
chromosome it falls on. When at most one mutation falls at `ℓ`, as under infinite sites, this is
the proportion of `X` carrying the mutant allele, taken as the alternate one (swapping the two
alleles of a site changes the sign of every frequency difference there, so `f4` does not depend
on this choice). It is `0` when `X` is empty.
