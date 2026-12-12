# Kackar-Harville unbiasedness of empirical BLUP

Plugging even, translation-invariant variance-component estimators into the BLUP keeps it unbiased, and its mean squared error is that of the BLUP plus the expected squared difference between the two predictors.

Let $y=X\beta+Zu+e$ be Gaussian with covariance $V(\theta)$ positive definite, let $t=k^\top\beta+m^\top u$ be a predictand with BLUP $\tilde t(\theta)$, and let $\hat\theta=\hat\theta(y)$ be an even ($\hat\theta(-y)=\hat\theta(y)$) and translation-invariant ($\hat\theta(y+X\gamma)=\hat\theta(y)$) estimator.

**Theorem (Kackar and Harville, 1984).** Under the hypotheses above the empirical BLUP $\hat t=\tilde t(\hat\theta)$ satisfies

$$
\mathbb{E}\,\hat t=\mathbb{E}\,t,\qquad \mathbb{E}(\hat t-t)^2=\mathbb{E}(\tilde t-t)^2+\mathbb{E}(\hat t-\tilde t)^2,
$$

whenever the expectations exist; ML and REML estimators satisfy the evenness and translation-invariance conditions.

## Depends on

None.

## Proof depends on

- [Minimality of the best linear unbiased predictor](../../../../Probability/linear-models-multivariate/generalized-least-squares/blup-mse-minimality.md)
- [Henderson's mixed-model equations](../../../../Probability/linear-models-multivariate/generalized-least-squares/is-mmesolution-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. BLUP and translation-invariant variance estimators.
2. Symmetry argument for unbiasedness.
3. Orthogonal MSE decomposition.

## Sources

- [R. N. Kackar and D. A. Harville, *Approximations for standard errors of estimators of fixed and random effects in mixed linear models*, Journal of the American Statistical Association 79 (1984), 853-862](https://doi.org/10.1080/01621459.1984.10477102)
