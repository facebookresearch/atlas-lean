# Joint law of latent scores and multi-view observations in iCluster

For `q + 1` proposed
groups and `n` matched observations, draw independent column pairs `(zⱼ, εⱼ)`. In each pair the
standard Gaussian score `zⱼ` and centered Gaussian noise `εⱼ` with covariance `diag(ψ)` are
independent, with each `ψᵢ > 0`. Set `xⱼ = W zⱼ + εⱼ`. The law returns the latent matrix with
columns `zⱼ` together with each view's rows of the observed matrix with columns `xⱼ`. A column uses
one score across all views; views can have different row counts. Labels are not part of the law.

## Sources

- R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §§2.2–2.4, equation (6), <https://doi.org/10.1093/bioinformatics/btp543>.
