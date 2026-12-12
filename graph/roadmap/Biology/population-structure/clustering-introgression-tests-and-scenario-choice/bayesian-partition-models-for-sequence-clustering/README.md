# Bayesian partition models for sequence clustering

Model-based clustering of aligned DNA sequences into genetically distinct groups (as in BAPS and hierBAPS) treats the partition of the sample itself as the unknown. Each cluster has its own site-wise allele frequencies with conjugate Dirichlet priors, which integrate out analytically, and a prior on partitions penalizes extra clusters; the posterior mode over partitions is then found by stochastic search, optionally re-clustering each cluster hierarchically.

- [Partition](partition.md)
- [Alignment](alignment.md)
- [Frequency Prior](frequency-prior.md)
- [Sequence Likelihood](sequence-likelihood.md)
- [Site Integral eq multi Beta](site-integral-eq-multi-beta-2.md)
- [Uniform On K dirichlet clustering](uniform-on-k-dirichlet-clustering.md)
- [Uniform-on-k partition prior and Dirichlet–multinomial clustering likelihood](uniform-on-k-partition-prior-and-dirichlet-multinomial-clustering-likelihood.md)
