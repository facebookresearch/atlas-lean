# Count splitting for latent variable inference

Selective inference for single-cell RNA-seq when the same counts are used both to estimate a latent variable (clusters, pseudotime) and to test genes for association with it. Splitting each count by binomial thinning yields a training and a test matrix that are independent under a Poisson model.

- [Poisson count splitting gives independent training and test counts](poisson-count-splitting-independence.md)
- [Correlation of count-split negative binomial counts](correlation-of-count-split-negative-binomial-counts.md)

- [Empirical Bayes batch-effect adjustment](empirical-bayes-batch-effect-adjustment/README.md)
- [Surrogate variable analysis](surrogate-variable-analysis/README.md)
- [Poisson Binomial Split](poisson-binomial-split.md)
- [Gaussian mixture optimal transport for trajectory inference](gaussian-mixture-optimal-transport-for-trajectory-inference/README.md)
- [Graph-regularized tensor completion of spatial transcriptomes](graph-regularized-tensor-completion-of-spatial-transcriptomes/README.md)
- [Pseudobulk differential expression](pseudobulk-differential-expression/README.md)
- [Single-cell sketching](single-cell-sketching/README.md)

## Further mathematical reading

- [Count splitting for inference on latent variables](bioinformatics-reading-guide.md)

## Surrogate variable model of expression heterogeneity

- [Surrogate variables from a singular value decomposition](surrogate-variables-of-svd.md)
- [Surrogate variables](exists-surrogate-variables.md)
- [The surrogate variable model in terms of surrogate variables](exists-expression-eq.md)
