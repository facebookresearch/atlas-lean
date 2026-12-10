# Rooted species-tree identifiability from unrooted weighted gene trees

For `n ≥ 3`,
two binary species phylogenies with positive finite edge lengths and arbitrary positive
finite edge mutation rates have the same rooted topology if their weighted multispecies
coalescents give the same joint law of all leaf distances. Rooted topology is recorded by
`SpeciesTree.clusters`, so exchanging the order of daughter populations is immaterial.

`Admissible` requires each label exactly once and positive non-root internal lengths;
`hpendant₁` and `hpendant₂` supply positive pendant lengths omitted by `SpeciesTree`.
Real-valued lengths and rates are finite. Rates may vary independently among branches;
the full clade indexes a positive rate for the ancestral population above the root.
The coalescent is the branchwise exponential/uniform-merger construction of Appendix A,
with mutation rates measured per coalescent time unit. There is no molecular-clock hypothesis.

## Sources

- G. Dasarathy, E. Mossel, R. Nowak and S. Roch, "Coalescent-based species tree estimation: a stochastic Farris transform" (2017), Theorem 3 and Definition 1, https://doi.org/10.48550/arXiv.1707.04300; published in Journal of Mathematical Biology (2022), https://doi.org/10.1007/s00285-022-01731-5.
