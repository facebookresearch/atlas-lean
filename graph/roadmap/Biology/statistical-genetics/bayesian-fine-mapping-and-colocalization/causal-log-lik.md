# Causal Log Lik

Log-likelihood `log L(Z; c, λ)` of the z-scores `Z` under the
single-causal-variant model with causal SNP `c` and non-centrality `λ`: the log
of the multivariate normal density with mean `causalMean S c lam` and covariance
`S`, reusing `multivariateGaussianPDFReal`.
