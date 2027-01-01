# Hachemeister regression credibility

In a random-coefficient regression model, the best linear estimator of a risk's coefficient vector shrinks its generalized least squares estimate toward the collective mean with a matrix credibility factor.

**Setting.** For risks $i=1,\dots,I$, independent with i.i.d. parameters $\Theta_i$, observations $X_i\in\mathbb{R}^{n_i}$ satisfy

$$
E[X_i\mid\Theta_i]=Y_i\,\beta(\Theta_i),\qquad E\big[\operatorname{Cov}(X_i\mid\Theta_i)\big]=\sigma^2V_i,
$$

with known design matrices $Y_i\in\mathbb{R}^{n_i\times p}$ of full column rank $p$, known positive definite $V_i$, and $\sigma^2>0$. Let $b=E[\beta(\Theta)]$ and let $T=\operatorname{Cov}(\beta(\Theta))$ be positive definite. Put $\hat b_i=(Y_i^{\top}V_i^{-1}Y_i)^{-1}Y_i^{\top}V_i^{-1}X_i$.

**Theorem (Hachemeister 1975).** The best inhomogeneous linear estimator of $\beta(\Theta_i)$ in mean square, over affine functions of the observations, is

$$
Z_i\hat b_i+(I_p-Z_i)\,b,\qquad Z_i=T\big(T+\sigma^2(Y_i^{\top}V_i^{-1}Y_i)^{-1}\big)^{-1}.
$$

With $p=1$, $Y_i$ a column of ones and $V_i$ diagonal with entries $1/w_{ij}$, this is the Bühlmann–Straub estimator.

## Depends on

- [Linear credibility premium](credibility-premium.md)

## Proof depends on

None.

## Sources

- C. A. Hachemeister, Credibility for regression models with application to trend, in Credibility: Theory and Applications, Academic Press (1975); [Casualty Actuarial Society abstract](https://www.casact.org/abstract/credibility-regression-models-application-trend)
