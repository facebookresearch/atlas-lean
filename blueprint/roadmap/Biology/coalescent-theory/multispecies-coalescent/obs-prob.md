# Obs Prob

The weight of the **observed gene tree** `g` of one gene, under the multispecies coalescent on
`T` and the deletion mechanism `D`: the sum of `geneTreeProb T (· = G) * D.prob G Y` over the
gene trees `G` (by their clusters) and the sets `Y` of taxa such that `G` restricted to `Y`
(`restrictClusters Y G`) is `g`. Here `geneTreeProb T (· = G)` is the weight of the gene tree `G`
under the multispecies coalescent on `T`, and `D.prob G Y` the probability that exactly the taxa
of `Y` are present, given `G`.
