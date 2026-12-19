# Robinson root-n estimation of the partially linear model

In a partially linear regression, partialling out kernel estimates of the conditional means given the nonparametric covariates lets least squares estimate the parametric coefficient at the root-n rate, with the same limit as if those conditional means were known.

**Setting.** Let $(Y_i,X_i,Z_i)$ be i.i.d., $X\in\mathbb{R}^p$, $Z\in\mathbb{R}^q$ continuously distributed with density $f$, and

$$
Y=X^\top\beta+g(Z)+e,\qquad E[e\mid X,Z]=0,
$$

with $g$ unknown. Let $\tilde X=X-E[X\mid Z]$, $\sigma^2(X,Z)=E[e^2\mid X,Z]$, assume $E\lVert X\rVert^4<\infty$, $E e^4<\infty$ and $\Phi=E[\tilde X\tilde X^\top]$ positive definite (so $X$ contains no constant and no function of $Z$). Let $\hat E[\cdot\mid Z_i]$ be Nadaraya-Watson estimates with a kernel of order $\ell$, bandwidth $a\to 0$ and trimming of observations with small estimated density, under the smoothness and rate conditions of Robinson (1988), including $na^{2q}\to\infty$ and $na^{4\ell}\to 0$, compatible when $\ell>q/2$.

**Theorem (Robinson 1988).** The estimator obtained by least squares of $Y_i-\hat E[Y\mid Z_i]$ on $X_i-\hat E[X\mid Z_i]$ over untrimmed observations satisfies

$$
\sqrt{n}(\hat\beta-\beta)\xrightarrow{d}N\big(0,\Phi^{-1}\Psi\Phi^{-1}\big),\qquad \Psi=E[\sigma^2(X,Z)\tilde X\tilde X^\top],
$$

the same limit as with known conditional means; under homoskedasticity the variance is $\sigma^2\Phi^{-1}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write the feasible estimator as the infeasible one plus terms in the kernel errors for $E[Y\mid Z]$ and $E[X\mid Z]$.
- Bound the cross term by the product of the two estimation errors, which is $o_p(n^{-1/2})$ under the bandwidth conditions.
- Show the remaining linear terms are degenerate U-statistics of order $o_p(n^{-1/2})$ and that trimming is asymptotically negligible.
- Apply the central limit theorem to $n^{-1/2}\sum\tilde X_ie_i$.

## Sources

- P. M. Robinson (1988), [Root-N-Consistent Semiparametric Regression](https://doi.org/10.2307/1912705), Econometrica 56(4), 931-954.
