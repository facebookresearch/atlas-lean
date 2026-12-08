# Feature-type-penalized graphical lasso

## Total expression and isoform ratios

- [Total expression of a gene](total-expression.md)
- [Isoform ratio](isoform-ratio.md)
- [The isoform ratios of an expressed gene sum to one](sum-isoform-ratio.md)
- [A dropped ratio is determined by the others](isoform-ratio-eq-one-sub.md)
- [The kept ratios satisfy no nontrivial affine relation](eq-zero-of-forall-sum-mul-isoform-ratio.md)
- [Choice of least abundant isoforms](is-least-abundant-choice.md)
- [Least abundant isoforms can be chosen](exists-is-least-abundant-choice.md)
- [Feature types](feature-type.md)
- [Network features](feature.md)
- [Gene of a feature](gene.md)
- [Type of a feature](type.md)
- [Association types](association-type.md)
- [Association type of a pair of feature types](association-type-2.md)
- [Feature values](feature-value.md)
- [Abundances from total expression and ratios](eq-mul-total-expression.md)

## The feature-type penalty matrix

- [The five penalties of the feature-type penalty matrix](penalties.md)
- [Penalty between features of distinct genes](cross.md)
- [Nonnegative penalties](nonneg.md)
- [Absolute values of the penalties](abs.md)
- [The cross-gene penalty is symmetric in the types](cross-comm.md)
- [Absolute value of a cross-gene penalty](abs-cross.md)
- [Nonnegative cross-gene penalties](cross-nonneg.md)
- [Nonzero cross-gene penalties](cross-ne-zero.md)
- [Absolute penalties are nonnegative](abs-nonneg.md)
- [Nonnegative penalties are their own absolute values](abs-eq-self.md)
- [The feature-type penalty matrix](penalty-matrix.md)
- [Diagonal penalty](penalty-matrix-apply-self.md)
- [Same-gene penalty](penalty-matrix-apply-of-ne-of-gene-eq.md)
- [Cross-gene penalty by feature types](penalty-matrix-apply-of-gene-ne.md)
- [The penalty matrix is symmetric](penalty-matrix-is-symm.md)
- [Nonnegative penalty matrix](penalty-matrix-nonneg.md)
- [Absolute value of the penalty matrix](abs-penalty-matrix.md)
- [Nonzero off-diagonal penalties](penalty-matrix-ne-zero.md)

## The estimate

- [The objective of Equation (1)](objective.md)
- [The feature-type-penalized precision estimate](is-estimate.md)
- [The objective through the Gaussian log-likelihood](objective-eq.md)
- [Equation (1) is a weighted graphical lasso](is-estimate-iff.md)
- [Uniqueness of the estimate](unique.md)
- [The entrywise absolute penalty matrix](of-abs-penalty-matrix.md)
- [Existence and uniqueness, unpenalized diagonal allowed](exists-unique-is-estimate.md)
- [Existence and uniqueness with a penalized diagonal](exists-unique-is-estimate-of-diag-ne-zer.md)
- [Without penalties a singular `S` has no estimate](not-is-estimate-zero-of-det-eq-zero.md)
- [Existence for sample covariances](exists-unique-is-estimate-sample-cov.md)
- [No unpenalized estimate for fewer samples than features](not-is-estimate-zero-sample-cov.md)

## Optimality conditions and the network

- [Optimality conditions](is-estimate-iff-exists-subgradient.md)
- [The diagonal of the covariance estimate](inv-apply-self.md)
- [An unpenalized diagonal keeps the variances](inv-apply-self-of-diag-eq-zero.md)
- [A precision matrix vanishes off its network](is-supported-on-markov-graph.md)
- [Entrywise bound at the estimate](abs-inv-sub-le.md)
- [Edges sit on the boundary](abs-inv-sub-eq-of-adj.md)
- [Screening](not-adj-of-abs-inv-sub-lt.md)

## Partial correlations and conditional independence

- [Partial correlation from the precision matrix](partial-corr.md)
- [Vanishing partial correlations](partial-corr-eq-zero-iff.md)
- [Edges are nonzero partial correlations](markov-graph-adj-iff-partial-corr-ne-zer.md)
- [Partial correlations lie in `(-1, 1)`](abs-partial-corr-lt-one.md)
- [Partial correlation in the Gaussian model with precision `Θ`](partial-correlation-submatrix-inv.md)
- [Conditional independence in the Gaussian model](cond-indep-fun-iff-not-adj.md)
