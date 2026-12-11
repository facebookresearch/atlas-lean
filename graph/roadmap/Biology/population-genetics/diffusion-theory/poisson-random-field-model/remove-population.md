# Removal of a population

Dropping population `k` maps a measure `μ` over the frequency
vectors of `P + 1` populations to its image under deleting the `k`-th coordinate
(`Fin.removeNth k`): the marginal of `μ` on the other `P` populations. For a measure with
density on `[0, 1]^{P+1}` it integrates the density over the frequency of population `k`
(`removePopulation_restrict_withDensity`).
