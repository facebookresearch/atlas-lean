# Is Consistent

A species tree estimator `φ`, which maps the observed gene trees of `m` genes to a family of
sets of taxa, is **statistically consistent** under the deletion mechanism `D` if, for every
model species tree `T` (`Admissible`), the weight of the event that `φ` returns the unrooted
topology of `T` from `m` independent genes,
`estimateProb T D φ m (unrootedTopology T.clusters)`, tends to one as `m → ∞`.
