# Grex eq posterior Mean

In the BGW-TWAS Bayesian variable-selection expression model, SNPs on the target gene's
chromosome within one million base pairs are cis; all others are trans. Reference genotypes
and the observed, covariate-adjusted expression are centered. The sampling model is
`E = Xcis wcis + Xtrans wtrans + ε` with iid `N(0, σε2)` residuals. Conditional on the shared
hyperparameters, independent latent indicators and Gaussian slabs induce independent
spike-and-slab effects, with separate cis/trans inclusion probabilities and slab variances.
The inclusion hyperpriors are `Beta(a c, b c)` and the variance hyperpriors are
`IG(k c, s c)`, where `true` is cis and `false` is trans. The parameters of these proper
hyperpriors and the residual variance are positive.

For the likelihood-defined posterior given `E, X`, the posterior mean of each effect is its
posterior inclusion probability times its conditional slab mean. Consequently, GReX with
exact posterior weights is the posterior mean of the test-cohort linear predictor, averaging
over eQTL inclusion uncertainty. Estimated weights define GReX by the same finite sum; the
posterior-mean identification is asserted when those estimates equal the exact quantities.
The finite first moments required for the stated posterior means are explicit; no moment
condition is imposed on slabs when excluded, or on the prior. Centering is a condition on
observed inputs, not a restriction on every outcome of the Gaussian sampling law. TWAS uses
this imputed expression in an association test with the phenotype.

Source (the model and the GReX sum: Material and Methods, Equations 1–5; the posterior-mean
identification above is not stated there): J. M. Luningham, J. Chen, S. Tang, et al.,
"Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through
Summary Statistics", American Journal of Human Genetics 107 (2020), 714–726,
https://doi.org/10.1016/j.ajhg.2020.08.022.
