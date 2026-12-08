# Linear mixed models and BLUP

## Mixed-model equations

See [Henderson's mixed-model equations](../../../Probability/linear-models-multivariate/generalized-least-squares/README.md#hendersons-mixed-model-equations) in Probability.

## The Gaussian mixed model

- [BLUP as a conditional law](cond-distrib-mixed-model.md)
- [BLUP is the conditional expectation](cond-exp-mixed-model.md)
- [Marginal law of the mixed-model response](map-mixed-model-response.md)
- [The phenotypic covariance is positive semidefinite](pos-semidef-phen-cov-of-pos-semidef.md)
- [Marginal mean of the mixed-model response](integral-mixed-model-response.md)
- [Marginal covariance of the mixed-model response](covariance-mixed-model-response.md)
- [Conditional law of the response given the random effects](cond-distrib-mixed-model-response.md)
- [Conditional mean of the response given the random effects](integral-cond-distrib-mixed-model-respon.md)
- [Conditional covariance of the response given the random effects](covariance-cond-distrib-mixed-model-resp.md)
- [Variance of a linear combination of the response](variance-contrast-mixed-model-response.md)

## LDpred-inf

- [The LDpred-inf posterior](cond-distrib-ldpred-inf.md)

## Marginal effects

- [Marginal association estimate of a marker](marginal-effect.md)
- [The mean of the marginal estimates](integral-marginal-effect.md)
- [The raw residual-product second moment of the marginal estimates](integral-marginal-effect-sub-mul.md)

## Average information for the Gaussian restricted log likelihood

- [Covariance At](covariance-at.md)
- [Score](score.md)
- [Observed](observed.md)
- [Fisher](fisher.md)
- [Average](average.md)

## Genotype classes and IBD relationship matrix of an autopolyploid full-sib family

- [Genotype law of an autopolyploid full-sib family](genotype-law.md)
- [Genotype classes of an autopolyploid full-sib family](genotype-classes.md)
- [Shared-copy matrix of an autopolyploid full-sib family](shared-copy-matrix.md)
- [IBD relationship matrix of an autopolyploid full-sib family](ibd-relationship-matrix.md)
- [Genotype classes and IBD relationship matrix of an autopolyploid full-sib family](genotype-classes-and-ibd-relationship-ma.md)
## Single-locus variance of actual relationship
- [Gene-dropping law of the Mendelian coins](coin-law.md)
- [Number of IBD pairs of gene copies](ibd-pairs.md)
- [IBD-sharing indicator](ibd-indicator.md)
- [IBD-sharing probability](ibd-coeff.md)
- [Actual relationship at one locus](actual-relationship.md)

## Additive–dominance confounding in the DGBLUP marker model

- [Confounding of additive and dominance marker effects with two genotype classes](not-injective-of-two-genotype-classes.md)
## Cross Population BLUP
- [Effect Covariance](effect-covariance.md)
- [Genotype Design](genotype-design.md)
- [Population Blocks](population-blocks.md)
- [Residual Covariance](residual-covariance.md)
- [Target Design](target-design.md)

## Pseudo Expectation Gauss Seidel

- [State](state.md)
- [Residual](residual.md)
- [Objective](objective.md)
- [Marker Step](marker-step.md)
- [Intercept Step](intercept-step.md)
- [Sweep](sweep.md)
- [Iterates](iterates.md)
- [Absorption](absorption.md)
- [Pseudo Variances](pseudo-variances.md)
- [Pseudo Sweep](pseudo-sweep.md)
- [Environment Design](environment-design.md)
- [Block Marker Step](block-marker-step.md)
- [Convergence and variance updates of Gauss–Seidel sweeps for SNP-BLUP](gauss-seidel-specification.md)

## Related topics

- [Random-intercept models and the design effect](../../../Probability/linear-models-multivariate/random-intercept-models-and-the-design-effect/README.md): random-intercept and crossed random-intercept designs of a linear mixed model, the intraclass correlation and the design effect.
- [Average-information REML](average-information-reml.md)
- [Bayesian sparse linear mixed model (BSLMM) and the PVE/PGE parameterization](bayesian-sparse-linear-mixed-model.md)
- [Cross-population BLUP with a genetic correlation (XPA)](cross-population-blup-posterior-mean.md)
- [Factor-analytic and recursive parametrizations of a trait covariance matrix](factor-analytic-and-recursive-trait-covariance-structures.md)
- [Multitrait Bayesian regression with Gaussian, spike–slab and kernel priors](multitrait-bayesian-regression-with-gaussian-and-spike-slab-priors.md)
- [Multitrait kernel random effect as a Gaussian regression on a factor of the kernel](multitrait-kernel-random-effect-as-regression-on-a-kernel-factor.md)
- [Combining ability and genotype-by-environment models](combining-ability-and-genotype-by-environment-models/README.md)
- [Additive-and-dominance genomic BLUP (DGBLUP)](additive-and-dominance-genomic-blup.md)
- [Eigen-rotation of genomic kernel models](eigen-rotation-of-genomic-kernel-models.md)
- [Factor-loading regression on environmental covariates for prediction in new environments](factor-loading-regression-on-environmental-covariates.md)
- [Pseudo-expectation Gauss–Seidel solver for SNP-BLUP](pseudo-expectation-gauss-seidel-solver-for-snp-blup.md)
- [Polyploid QTL models, genomic regression and realised relationship](polyploid-qtl-and-genomic-regression/README.md)
