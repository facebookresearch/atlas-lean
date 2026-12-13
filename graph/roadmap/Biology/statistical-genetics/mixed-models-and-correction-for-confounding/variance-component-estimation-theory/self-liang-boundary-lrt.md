# Self-Liang chi-bar-square law of the likelihood ratio test on the boundary

When the true parameter lies on the boundary, such as a zero variance component, twice the log likelihood ratio converges to a difference of squared distances from a Gaussian vector to two approximating cones; when the null cone is a linear subspace inside a convex cone this is a chi-bar-square law.

Let $X_1,\dots,X_n$ be independent with density $f(\cdot;\theta)$ satisfying the usual smoothness and identifiability conditions, let $\Theta$ and the null set $\Theta_0$ be approximated at the true $\theta_0$ by closed cones $C_\Theta\supseteq C_0$ (Chernoff regularity), let $\mathcal{I}=\mathcal{I}(\theta_0)$ be positive definite, $\|x\|_{\mathcal{I}}^2=x^\top\mathcal{I}x$, and let $\Lambda_n=2\bigl(\sup_{\Theta}\ell_n-\sup_{\Theta_0}\ell_n\bigr)$.

**Theorem (Self and Liang, 1987).** Under the hypotheses above, with $Z\sim N(0,\mathcal{I}^{-1})$,

$$
\Lambda_n\Rightarrow\inf_{\theta\in C_0}\|Z-\theta\|^2_{\mathcal{I}}-\inf_{\theta\in C_\Theta}\|Z-\theta\|^2_{\mathcal{I}}.
$$

If $C_0$ is a linear subspace and $C_\Theta$ a closed convex cone, the limit is a chi-bar-square mixture of chi-square laws; testing one variance component equal to zero with the other parameters interior gives $\tfrac12\chi^2_0+\tfrac12\chi^2_1$ (Stram and Lee, 1994). When nuisance parameters also lie on the boundary the limit need not be of this mixture form.

## Depends on

None.

## Proof depends on

- [Wilks' theorem, supremum form](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-i-sup-lo.md)
- [Fisher information is the second moment of the score](../../../../Probability/statistical-estimation/asymptotic-normality-of-maximum-likelihood/integral-score-sq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Boundary parameters and Chernoff's cone approximation.
2. Quadratic expansion of the log-likelihood.
3. Chi-bar-square limit and the one-component mixture.

## Sources

- [S. G. Self and K.-Y. Liang, *Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions*, Journal of the American Statistical Association 82 (1987), 605-610](https://doi.org/10.1080/01621459.1987.10478472)
- [D. O. Stram and J. W. Lee, *Variance components testing in the longitudinal mixed effects model*, Biometrics 50 (1994), 1171-1177](https://doi.org/10.2307/2533455)
