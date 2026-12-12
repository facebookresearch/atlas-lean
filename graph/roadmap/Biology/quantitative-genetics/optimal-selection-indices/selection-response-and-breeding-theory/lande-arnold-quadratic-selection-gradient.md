# Lande-Arnold quadratic selection gradient

For a normally distributed multivariate phenotype, the directional and quadratic selection gradients obtained from selection differentials equal the average gradient and the average Hessian of relative fitness, so the quadratic gradient measures mean curvature of the fitness surface.

Let $z\in\mathbb{R}^k$ be normal with mean $\bar z$ and positive definite covariance $P$, let relative fitness $w(z)\ge0$ satisfy $\mathbb{E}w=1$, be twice continuously differentiable with $w$, $\nabla w$ and $\nabla^2w$ integrable against the normal law, and $w$ square integrable, and let $S=\operatorname{Cov}(w,z)$ and $C=\operatorname{Cov}\bigl(w,(z-\bar z)(z-\bar z)^\top\bigr)=P^\ast-P+SS^\top$, where $P^\ast$ is the covariance after selection.

**Theorem (Lande and Arnold, 1983).** Under the hypotheses above

$$
\beta:=P^{-1}S=\mathbb{E}\,\nabla w(z),\qquad \gamma:=P^{-1}CP^{-1}=\mathbb{E}\,\nabla^2w(z).
$$

Since $w\in L^2$, $\beta$ and $\gamma$ are also the coefficients of the least-squares quadratic regression $w\approx\alpha+\beta^\top(z-\bar z)+\tfrac12(z-\bar z)^\top\gamma(z-\bar z)$ under normality (the Stein identities alone do not need $w\in L^2$); negative eigenvalues of $\gamma$ indicate stabilizing and positive ones disruptive selection.

## Depends on

None.

## Proof depends on

- [Stein's lemma in Lande's form](../../lande-s-selection-gradient/integral-sub-mul-gaussian-real.md)
- [The Lande–Arnold selection gradient](../../lande-s-selection-gradient/selection-differential-div-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stabilizing/correlational selection differential C.
2. Quadratic regression of fitness and gamma = P^{-1} C P^{-1}.
3. Gaussian identities via Stein's lemma for gradient and Hessian.

## Sources

- [R. Lande and S. J. Arnold, *The measurement of selection on correlated characters*, Evolution 37 (1983), 1210-1226](https://doi.org/10.1111/j.1558-5646.1983.tb00236.x)
