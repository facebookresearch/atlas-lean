# Minorize–maximize REML for variance components

Restricted maximum likelihood (REML) estimates of the variance components of a linear mixed model can be computed by an MM iteration: each step minimizes a surrogate that majorizes the negative restricted log-likelihood, which yields a closed-form multiplicative update that keeps every component positive as long as each quadratic form $y^\top P V_k P y$ stays positive, and never decreases the likelihood.

- [Multiplicative MM update for REML variance components](multiplicative-mm-update-for-reml-variance-components.md)
