# Effect Prior

A finite mixture of bivariate normal priors for the additive and dominance effects (a, d) of one
SNP: component r has weight `weights r` (non-negative, summing to 1), mean `mean r` and positive
semidefinite covariance `covariance r`. Veyrieras et al. (2008, Methods, "Bayesian Regression
Model") draw (a, d) from mixtures of normal distributions centred on 0; the means here are
arbitrary.
