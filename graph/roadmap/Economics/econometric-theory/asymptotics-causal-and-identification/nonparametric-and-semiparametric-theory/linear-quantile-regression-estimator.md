# Linear quantile regression estimator

The regression quantile minimizes an asymmetric absolute loss, the check function, over linear predictors; under a linear conditional quantile model it targets the coefficient of the conditional quantile at the chosen level.

**Setting.** Let $(y_i,x_i)_{i=1}^n$ be observations with $x_i\in\mathbb{R}^k$, let $\tau\in(0,1)$ (endpoints excluded), and define the check function

$$
\rho_\tau(u)=u\,(\tau-\mathbf{1}\{u<0\}),\qquad u\in\mathbb{R}.
$$

The conditional quantile is $Q_\tau(Y\mid X)=\inf\{y:F_{Y\mid X}(y)\ge\tau\}$.

**Definition (regression quantile).** A regression quantile is any

$$
\hat\beta(\tau)\in\arg\min_{b\in\mathbb{R}^k}\sum_{i=1}^n\rho_\tau(y_i-x_i^\top b).
$$

The objective is convex and piecewise linear; when the design matrix has rank $k$ the set of minimizers is a nonempty compact convex polyhedron containing a point that interpolates at least $k$ observations. For $\tau=1/2$ it is least absolute deviations.

**Definition (linear quantile model).** The linear conditional quantile model at level $\tau$ holds if $Q_\tau(Y\mid X)=X^\top\beta(\tau)$ almost surely. If $E\lVert X\rVert<\infty$ and $E\lvert Y\rvert<\infty$, then $\beta(\tau)$ minimizes $b\mapsto E[\rho_\tau(Y-X^\top b)]$, uniquely if the conditional density $f_{Y\mid X}(\cdot\mid X)$ is continuous at $X^\top\beta(\tau)$ almost surely and the finite matrix $E[f_{Y\mid X}(X^\top\beta(\tau)\mid X)XX^\top]$ is positive definite.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Koenker and G. Bassett (1978), [Regression Quantiles](https://doi.org/10.2307/1913643), Econometrica 46(1), 33-50.
