# Direct Monte Carlo estimation of the coalescent likelihood

Fix a parameter $\theta$ and observed data $D_n$ for a sample of $n\ge 1$ chromosomes. Let $H_1,\ldots,H_R$ be independent draws from the coalescent history law $P_\theta$, where $R\ge 1$ is an integer. Write $q_\theta(D_n\mid H_i)$ for the conditional probability of the data given the $i$th history.

The direct Monte Carlo estimator in equation (6.7.5) is unbiased for the [genealogy-integrated likelihood](coalescent-likelihood-kernel.md) $L(\theta)$:

$$
\widehat L_R(\theta)=\frac{1}{R}\sum_{i=1}^R q_\theta(D_n\mid H_i),
\qquad \mathbb E[\widehat L_R(\theta)]=L(\theta).
$$

## Depends on

- [The genealogy-integrated likelihood and its kernels](coalescent-likelihood-kernel.md)
- [Sample mean](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)

## Proof depends on

- [The sample mean is unbiased under a common mean](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/is-unbiased-sample-mean-of-common-mean.md)

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Sections 6.7 (equations (6.7.2), (6.7.4), (6.7.5)) and 9.4 (equation (9.4.1)).
