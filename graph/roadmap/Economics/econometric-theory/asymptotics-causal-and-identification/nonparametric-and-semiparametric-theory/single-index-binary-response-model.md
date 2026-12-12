# Single-index and semiparametric binary response models

A single-index model lets a response depend on covariates only through one linear index with an unknown link; the semiparametric binary response model is its threshold-crossing case, with the error law left free apart from a location or index restriction.

**Setting.** Let $(Y,X)$ be a random vector with $Y\in\mathbb{R}$, $X\in\mathbb{R}^k$, $E\lvert Y\rvert<\infty$, observed through an i.i.d. sample $(Y_i,X_i)_{i=1}^n$, and let $\beta\in\mathbb{R}^k$.

**Definition (single-index model).** The single-index model holds if there is a measurable $G:\mathbb{R}\to\mathbb{R}$, not almost surely constant on the support of $X^\top\beta$, such that

$$
E[Y\mid X]=G(X^\top\beta)\quad\text{almost surely.}
$$

**Definition (semiparametric binary response model).** The binary response model is

$$
Y=\mathbf{1}\{X^\top\beta+U>0\},
$$

with latent $U$ whose conditional law given $X$ is unrestricted except for one of:

- the median restriction $P(U\le 0\mid X)\ge 1/2$ and $P(U\ge 0\mid X)\ge 1/2$;
- the index restriction: the conditional law of $U$ given $X$ depends on $X$ only through $X^\top\beta$ (for example, $U$ independent of $X$), so that $P(Y=1\mid X)=G(X^\top\beta)$ with $G$ valued in $[0,1]$.

**Normalization.** Because $\mathbf{1}\{cX^\top\beta+cU>0\}=\mathbf{1}\{X^\top\beta+U>0\}$ for every $c>0$, $\beta$ is at most identified up to positive scale; one may impose $\lVert\beta\rVert=1$ for $\beta\ne0$, or normalize a chosen nonzero coefficient to have absolute value $1$, preserving its sign under the median restriction. With an unrestricted link, replacing $\beta$ by $-\beta$ and $G(v)$ by $G(-v)$ leaves the conditional mean unchanged, so a separate sign normalization is needed. Under the index restriction an intercept is absorbed into $G$, so $X$ contains no constant.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Ichimura (1993), [Semiparametric least squares (SLS) and weighted SLS estimation of single-index models](https://doi.org/10.1016/0304-4076(93)90114-k), Journal of Econometrics 58, 71-120.
- C. F. Manski (1975), [Maximum score estimation of the stochastic utility model of choice](https://doi.org/10.1016/0304-4076(75)90032-9), Journal of Econometrics 3, 205-228.
