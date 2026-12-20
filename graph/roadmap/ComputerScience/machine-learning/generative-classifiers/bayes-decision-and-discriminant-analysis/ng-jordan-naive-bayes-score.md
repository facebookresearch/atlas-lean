# Naive Bayes log odds and the strict decision threshold

For a binary label $b\in\{T,F\}$, let $\pi_b$ denote its prior and $f_{ib}$ the class factor for coordinate $i$ among $n\ge 1$ features:

- On $\{0,1\}^n$, use $f_{ib}(1)=q_{ib}$ and $f_{ib}(0)=1-q_{ib}$, where $q_{ib}$ is the class probability of a one at coordinate $i$.
- On $[0,1]^n$, use the normal density with class mean $\mu_{ib}$ and variance $\sigma_i^2>0$ shared between classes.

For positive priors and positive factors at $x$, the score is

$$
L(x)=\log\frac{\pi_T}{\pi_F}+\sum_{i=1}^n\log\frac{f_{iT}(x_i)}{f_{iF}(x_i)}.
$$

The classifier returns $T$ for $L(x)>0$ and $F$ otherwise, including at zero. Write $L_\infty,h_{\mathrm{Gen},\infty}$ for the score and classifier with the population parameters and $\widehat L,h_{\mathrm{Gen}}$ for those with the fitted parameters. Equation (2) gives no real log ratio at a zero numerator or denominator.

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Parameters of a categorical naive Bayes model](../naive-bayes-classifiers/params.md)
- [Parameters of Gaussian discriminant analysis](../gaussian-discriminant-analysis/params.md)
- [Multivariate Gaussian density with a precision matrix](../gaussian-discriminant-analysis/gaussian-density.md) in one dimension, with precision $1/\sigma_i^2$.

## Proof depends on

None.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §2, PDF p. 2, equation (2) and the following paragraph; §3, PDF pp. 3 and 4, population rule and discriminant before Theorem 4.
