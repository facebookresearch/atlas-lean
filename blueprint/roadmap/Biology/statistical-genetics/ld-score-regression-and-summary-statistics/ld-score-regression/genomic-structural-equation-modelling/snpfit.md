# SNPFit

A regular SNP comparison for a fixed fitted factor loading column. Marginal effects are
standardized, and their full sampling covariance can contain cross-trait dependencies.
The common pathway fits the SNP-to-indicator effects to `β • l`, so `β` is the exogenous SNP's
path to the latent factor. The independent paths saturate the SNP-to-indicator effects;
both models retain the same remaining fit statistic.
