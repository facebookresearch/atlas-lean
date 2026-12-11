# Parameters of the shared Gaussian score model

Parameters for `T` matched views with `d`
stacked rows and `q` latent coordinates: a view for each feature row, the loading matrix `W`, and
the noise variances `ψ`. The rows over a view `t` give that view's loadings and variances. Strict
positivity is imposed on the noise variances alone, not on the rank of the loadings.
