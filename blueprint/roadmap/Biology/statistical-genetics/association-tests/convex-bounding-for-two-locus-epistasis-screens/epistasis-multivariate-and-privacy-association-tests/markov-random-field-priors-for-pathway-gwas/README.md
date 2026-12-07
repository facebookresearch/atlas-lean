# Markov random field priors for pathway GWAS

Bayesian gene-level association analysis in which the unknown association labels of the genes in a pathway receive a nearest-neighbour Gibbs (Ising-type) prior on the pathway graph, so that interacting genes tend to share association status. The posterior is again a Markov random field, with auto-logistic full conditionals that drive Gibbs sampling, iterated conditional modes and posterior-probability decision rules.

- [Pathway Gibbs prior is an auto-logistic MRF](pathway-gibbs-prior-is-an-auto-logistic-mrf.md)
- [Posterior of a pathway MRF prior is an MRF](posterior-of-a-pathway-mrf-prior-is-an-mrf.md)
- [ICM never decreases the pathway posterior](icm-never-decreases-the-pathway-posterior.md)
- [Bayes rule for 0-1 loss in pathway GWAS](bayes-rule-for-0-1-loss-in-pathway-gwas.md)
- [Posterior expected FDR rule for pathway GWAS](posterior-expected-fdr-rule-for-pathway-gwas.md)
