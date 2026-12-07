# Dispersion shrinkage for RNA-seq counts

Differential expression analysis of RNA-seq counts models each gene with a negative binomial distribution whose dispersion is the squared coefficient of variation of biological variability. With few replicates the gene-wise dispersion is poorly estimated, so empirical Bayes methods shrink it toward a prior learned across all genes; a log-normal prior matches the observed spread of dispersions across genes and avoids over-shrinking them to a common value.

- [Expression Law](expression-law.md)
- [Count Law](count-law.md)
- [Count Mass](count-mass.md)
- [Posterior Density](posterior-density.md)
- [Pseudo Log Likelihood](pseudo-log-likelihood.md)
- [Dispersion Penalty](dispersion-penalty.md)
- [Group Samples](group-samples.md)
- [Is Empirical Quantile](is-empirical-quantile.md)
- [Robust Variance](robust-variance.md)
- [Sampling Noise](sampling-noise.md)
- [Prior Variance Estimate](prior-variance-estimate.md)
- [Pseudo Experiment](pseudo-experiment.md)
- [Unnormalized Mean Variance](unnormalized-mean-variance.md)
- [Two Group Wald](two-group-wald.md)
- [Empirical Local FDR](empirical-local-fdr.md)
- [Log normal empirical bayes dispersion](log-normal-empirical-bayes-dispersion.md)
- [Log-normal empirical Bayes shrinkage of negative binomial dispersion](log-normal-empirical-bayes-shrinkage-of-negative-binomial-dispersion.md)
