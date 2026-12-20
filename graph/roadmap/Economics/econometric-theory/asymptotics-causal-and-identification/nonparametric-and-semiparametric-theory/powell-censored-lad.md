# Powell censored least absolute deviations estimator

In censored regression with a zero conditional median error, least absolute deviations fitted to the censored regression function is strongly consistent and asymptotically normal without any distributional assumption on the error.

**Setting.** Let $(y_i,x_i)$ be i.i.d. with $y=\max(0,x^\top\beta_0+u)$, $\operatorname{Med}(u\mid x)=0$, the conditional density $f(\cdot\mid x)$ of $u$ continuous and positive at $0$, $E\lVert x\rVert^3<\infty$, and $\beta_0$ interior to a compact $B$. Assume

$$
C_0=E[f(0\mid x)\mathbf{1}\{x^\top\beta_0>0\}xx^\top],\qquad N_0=E[\mathbf{1}\{x^\top\beta_0>0\}xx^\top]
$$

are positive definite, together with the remaining regularity conditions of Powell (1984).

**Theorem (Powell 1984).** Any minimizer

$$
\hat\beta\in\arg\min_{b\in B}\frac{1}{n}\sum_{i=1}^n\lvert y_i-\max(0,x_i^\top b)\rvert
$$

converges to $\beta_0$ almost surely, and

$$
\sqrt{n}(\hat\beta-\beta_0)\xrightarrow{d}N\Big(0,\tfrac14C_0^{-1}N_0C_0^{-1}\Big).
$$

## Depends on

- [Linear quantile regression estimator](linear-quantile-regression-estimator.md)

## Proof depends on

None.

## Expansion

- Use $\operatorname{Med}(y\mid x)=\max(0,x^\top\beta_0)$ to identify $\beta_0$ under the rank condition.
- Prove a uniform strong law for the objective over compact $B$ to get consistency.
- Derive an asymptotic first-order condition and apply stochastic equicontinuity to the nonsmooth score to obtain normality.

## Sources

- J. L. Powell (1984), [Least absolute deviations estimation for the censored regression model](https://doi.org/10.1016/0304-4076(84)90004-6), Journal of Econometrics 25, 303-325.
