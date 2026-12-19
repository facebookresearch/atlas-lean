# Han-Sherman maximum rank correlation estimator

Maximizing the rank correlation between outcomes and a candidate index consistently estimates the index coefficients of a monotone generalized regression model up to scale, and the estimator is root-n asymptotically normal by U-process theory.

**Setting.** Let $(y_i,x_i)$ be i.i.d. with $y=D(F(x^\top\beta_0,u))$, $D$ nondegenerate and weakly increasing, $F$ strictly increasing in each argument, $u$ independent of $x$; the support of $x$ is not in a proper linear subspace; one regressor with nonzero coefficient has everywhere positive density given the others; and the free coefficients $\theta$ (after fixing that coefficient at $1$) lie in the interior of a compact set. Let $\hat\theta$ maximize

$$
G_n(\theta)=\frac{1}{n(n-1)}\sum_{i\neq j}\mathbf{1}\{y_i>y_j\}\mathbf{1}\{x_i^\top\beta(\theta)>x_j^\top\beta(\theta)\}.
$$

**Theorem (Han 1987; Sherman 1993).** $\hat\theta\to\theta_0$ in probability. With $\tau(z,\theta)=E[\mathbf{1}\{y>Y\}\mathbf{1}\{x^\top\beta(\theta)>X^\top\beta(\theta)\}+\mathbf{1}\{Y>y\}\mathbf{1}\{X^\top\beta(\theta)>x^\top\beta(\theta)\}]$ for an independent copy $(Y,X)$, under Sherman's smoothness conditions,

$$
\sqrt{n}(\hat\theta-\theta_0)\xrightarrow{d}N(0,V^{-1}\Delta V^{-1}),\qquad 2V=E\nabla_2\tau(\cdot,\theta_0),\quad \Delta=E\nabla_1\tau(\cdot,\theta_0)\nabla_1\tau(\cdot,\theta_0)^\top,
$$

with $V$ negative definite.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Show the population rank correlation is uniquely maximized at $\theta_0$ by monotonicity of $D\circ F$.
- Prove consistency via a uniform law of large numbers for U-processes.
- Decompose $G_n$ by the Hoeffding projection and show the degenerate part is $o_p(n^{-1})$ uniformly on shrinking neighborhoods, then apply the quadratic-approximation argmax argument.

## Sources

- A. K. Han (1987), [Non-parametric analysis of a generalized regression model](https://doi.org/10.1016/0304-4076(87)90030-3), Journal of Econometrics 35, 303-316.
- R. P. Sherman (1993), [The Limiting Distribution of the Maximum Rank Correlation Estimator](https://doi.org/10.2307/2951780), Econometrica 61(1), 123-137.
