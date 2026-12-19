# Firpo-Fortin-Lemieux unconditional quantile regression

The effect of a small location shift in a covariate on an unconditional quantile of the outcome equals the average derivative of the conditional mean of the recentered influence function, which equals the observed regression derivative whenever covariate support identifies that conditional mean and its derivative.

**Setting.** Let $Y=h(X,\varepsilon)$ with $\varepsilon$ independent of $X\in\mathbb{R}^k$, so $F_{Y\mid X}(y\mid x)=P(h(x,\varepsilon)\le y)$ is defined for all $x$. Fix $\tau\in(0,1)$, let $q_\tau$ be the $\tau$-quantile of $Y$, and for $t$ near $0$ let $F_{Y,t}(y)=\int F_{Y\mid X}(y\mid x+te_1)\,dF_X(x)$ be the law of $Y$ when $X_1$ is shifted by $t$. Assume $(t,y)\mapsto F_{Y,t}(y)$ is continuously differentiable near $(0,q_\tau)$ with $f_Y(q_\tau)=\partial_yF_{Y,0}(q_\tau)>0$, and that $\partial_{x_1}F_{Y\mid X}(y\mid x)$ is continuous and dominated by an integrable function uniformly for $y$ near $q_\tau$. Define

$$
\operatorname{RIF}(y;q_\tau)=q_\tau+\frac{\tau-\mathbf{1}\{y\le q_\tau\}}{f_Y(q_\tau)}.
$$

Assume further that the covariate distribution identifies $\mathbb{E}[\operatorname{RIF}(Y;q_\tau)\mid X=x]$ and its partial derivative in $x_1$ almost everywhere (for instance, $X$ has a positive density on an open set of full $F_X$-measure on which the conditional expectation is continuously differentiable).

**Theorem (Firpo, Fortin and Lemieux 2009).** The unconditional quantile partial effect satisfies

$$
\frac{d}{dt}q_\tau(F_{Y,t})\Big\vert_{t=0}=\int\frac{\partial E[\operatorname{RIF}(Y;q_\tau)\mid X=x]}{\partial x_1}\,dF_X(x)=-\frac{1}{f_Y(q_\tau)}\int\partial_{x_1}F_{Y\mid X}(q_\tau\mid x)\,dF_X(x).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Firpo, N. M. Fortin and T. Lemieux (2009), Unconditional quantile regressions, Econometrica 77(3), 953-973.
- NBER technical working paper version: [Unconditional Quantile Regressions](https://doi.org/10.3386/t0339) (2007).
