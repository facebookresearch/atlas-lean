# Neutral Modifier Model

A neutral modifier model on a finite type `ι` of selected haplotypes and a type `μ` of
modifier alleles. It consists of a biparental transmission function `T(i ← j, k) ≥ 0` with
`∑ i, T(i ← j, k) = 1` and `T(i ← j, k) = T(i ← k, j)` for all `i, j, k`; genotype viabilities
`w j k = w k j ≥ 0` that depend only on the selected haplotypes, so they are independent of the
modifier alleles; a recombination probability `r` with `0 ≤ r ≤ 1`; and transmission
probabilities `T(ai ← aj | bk) ≥ 0` and `T̃(ai ← aj | bk) ≥ 0`, without and with recombination
between the modifier locus and the selected loci, each summing to `1` over `i` for all
`a, j, b, k` and each unchanged when the modifier alleles are exchanged:
`T(ai ← aj | bk) = T(bi ← bj | ak)` and `T̃(ai ← aj | bk) = T̃(bi ← bj | ak)`.
`transmission a i j b k` denotes `T(ai ← aj | bk)` and `recombinedTransmission a i j b k`
denotes `T̃(ai ← aj | bk)`.
