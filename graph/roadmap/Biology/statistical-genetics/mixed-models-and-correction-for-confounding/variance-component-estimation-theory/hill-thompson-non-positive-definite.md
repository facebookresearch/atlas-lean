# Hill-Thompson probability of non-positive-definite genetic covariance estimates

In balanced multivariate one-way designs, the ANOVA estimate of the between-group genetic covariance matrix fails to be positive definite exactly when the smallest root of a matrix ratio is at most one, which happens with high probability for many traits.

Let $g$ groups of $n$ individuals have $k$ traits, with between- and within-group mean-square matrices $B$ and $W$, $W$ positive definite, true between-group covariance $\Sigma_b$ positive definite, multivariate normality, and the ANOVA estimator $\hat\Sigma_b=(B-W)/n$.

**Theorem (Hill and Thompson, 1978).** Under the hypotheses above

$$
\hat\Sigma_b\ \text{is not positive definite}\iff\lambda_{\min}(W^{-1}B)\le1,
$$

and the probability of this event, computed from the joint law of the roots of $W^{-1}B$, can be large even when $\Sigma_b$ is positive definite and increases rapidly with $k$.

## Depends on

None.

## Proof depends on

- [Spectral REML criterion for GREML variance components](../../greml-and-haseman-elston-estimation-of-snp-herit/spectral-log-lik.md)
- [Gauss–Markov covariance minimality](../../../../Probability/linear-models-multivariate/gauss-markov-covariance-minimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivariate one-way MANOVA estimators.
2. Characterization via eigenvalues of W^{-1}B.
3. Probability bounds and approximations.

## Sources

- [W. G. Hill and R. Thompson, *Probabilities of non-positive definite between-group or genetic covariance matrices*, Biometrics 34 (1978), 429-439](https://doi.org/10.2307/2530605)
