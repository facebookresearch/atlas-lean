# Environmental factor-loading regression and prediction

**Environmental factor-loading regression and prediction** (Hu, Rincent and Runcie,
*MegaLMM improves genomic predictions in new environments using environmental covariates*,
Genetics (2024), iyae171, https://doi.org/10.1093/genetics/iyae171, Materials and methods,
Equations 1–5).

Construct the hierarchical factor model and its posterior-sample genetic predictions for old
and new genotypes. `Model` records the factorization, the `k + t` independent univariate mixed
models, the Gaussian environmental regression conditional on scales and precisions, inverse-gamma
scale priors, gamma precision priors, and multiplicative-gamma shrinkage. `Gon` uses the new
covariate designs; `Gnn` uses the kriged factors `Kno * K⁻¹ * F`. Measured entries are selected by
`observations`; the law of `Gon` and `Gnn` given them is `posteriorPredictionLaw`.

The finite dimensions and positive parameters ensure proper Gaussian and gamma laws. `K` is
positive definite, so its inverse is an ordinary inverse. Gamma arguments are shape and rate;
`δshape` and `δrate` specify the increment priors without asserting realized monotonic shrinkage.
The source instance is `δshape r = if r.val = 0 then α₁ else α₂` and
`δrate r = if r.val = 0 then β₁ else β₂`, with all four parameters positive.
The index map `group` specifies scale sharing: `s = L` and `group l r = l` gives the shared
`σ²_l` convention; distinct groups give `σ²_lk`. The paper fits the posterior by Gibbs sampling;
no convergence or computational-efficiency claim is part of this model specification.
