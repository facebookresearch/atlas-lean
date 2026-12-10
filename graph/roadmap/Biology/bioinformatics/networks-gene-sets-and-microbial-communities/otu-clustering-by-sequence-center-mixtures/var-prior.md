# Prior on the cluster variances

For `k` clusters, a shape `a`, a rate `b` and bounds `L`
and `U`, `varPrior k a b L U` is the product law `Measure.pi` of `k` copies of
`truncInvGammaMeasure a b L U`: independent variances, each inverse-gamma with shape `a` and rate
`b` conditioned on `[L, U]`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model") and Section 2.4 ("Prior setting"), doi:10.1093/bioinformatics/btq725.
