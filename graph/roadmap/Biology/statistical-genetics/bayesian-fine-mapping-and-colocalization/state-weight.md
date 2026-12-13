# State Weight

The prior weight of an eQTN state of the gene: `p0` for the null state `none` (no eQTN) and
`(1 - p0) * annotationPrior Λ δ j` for the state `some j` in which SNP j is the single eQTN
(Veyrieras et al. 2008, Methods, "The Hierarchical Model"). No range is assumed on `p0`.
