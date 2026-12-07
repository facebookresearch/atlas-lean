# Identifiability of phylogenetic tree mixtures

In a regression across finitely many species, the true design, predictor measurement error,
residual and response measurement error are independent centred Gaussian random quantities with
arbitrary covariance matrices. The observed GLS estimator `β̂` has conditional mean `K β` given
the observed design `D_o = D_t + U`, where `K` is the reliability matrix
`K = I - (D_oᵀ V⁻¹ D_o)⁻¹ D_oᵀ V⁻¹ vec⁻¹(V_u V_o⁻¹ vec D_o)`, with `V = V_t + V_e` the total
response covariance and `V_o = V_d + V_u` the observed-design covariance. The corrected
estimator `K⁻¹ β̂` has conditional mean `β` at almost every observed design for which `K` is
invertible.

`Matrix.vec` stacks columns, indexed by predictor–species pairs; the map sending a vector `v`
to the matrix with entries `v (j, i)` is its inverse. The model requires nonsingular total
response and observed-design covariances, and an almost surely nonsingular observed GLS Gram
matrix. Integrability of the naive estimator, and of the corrected estimator for the refinement,
is explicit because the inverses are random and Bochner conditional expectation requires it.
No diagonal covariance or independence between species or between predictors is assumed.

## Sources

- T. F. Hansen and K. Bartoszek, "Interpreting the evolutionary regression: the interplay between observational and biological errors in phylogenetic comparative studies", Systematic Biology 61 (2012), 413–425, https://doi.org/10.1093/sysbio/syr122; K. Bartoszek, "Multivariate Aspects of Phylogenetic Comparative Methods", Section 3.1, eqs. (3.1)–(3.2), https://doi.org/10.48550/arXiv.2412.09325.
