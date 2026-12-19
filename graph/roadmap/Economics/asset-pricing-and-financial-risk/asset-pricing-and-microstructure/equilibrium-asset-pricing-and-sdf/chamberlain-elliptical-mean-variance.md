# Chamberlain characterization of mean-variance distributions

With a riskless asset, the expected utility of every portfolio depends only on the mean and variance of its return, for every utility function, exactly when the vector of risky returns is elliptically distributed, an affine image of a spherically symmetric random vector.

**Setting.** A one-period market with riskless gross return $R_f$ and $n\ge1$ risky returns $R=(R_1,\dots,R_n)^\top$ with finite second moments. Portfolio returns are $R_f+w^\top(R-R_f\mathbf{1})$ for $w\in\mathbb{R}^n$. Mean-variance utility holds if for every bounded continuous $u:\mathbb{R}\to\mathbb{R}$ there is a function $V_u$ with

$$
E\big[u(R_f+w^\top(R-R_f\mathbf{1}))\big]=V_u\big(E[R_f+w^\top(R-R_f\mathbf{1})],\operatorname{Var}(w^\top(R-R_f\mathbf{1}))\big)\qquad\text{for all }w\in\mathbb{R}^n.
$$

**Theorem (Chamberlain 1983).** Mean-variance utility holds if and only if there are $m\in\mathbb{R}^n$, an $n\times k$ matrix $A$ and a spherically symmetric random vector $Y$ in $\mathbb{R}^k$ (its law invariant under orthogonal transformations) with

$$
R\overset{d}{=}m+AY.
$$

Portfolio choice then reduces to the [mean-variance frontier](mean-variance-frontier-portfolio.md) when the covariance matrix is positive definite.

## Expansion

- Sufficiency: for elliptical $R$, $w^\top(R-m)\overset{d}{=}\|A^\top w\|\,Y_1$, so the law of each portfolio return depends only on its mean and $\|A^\top w\|^2$, a multiple of its variance.
- Necessity: taking $u$ ranging over bounded continuous functions shows that the law of $w^\top R$ depends only on its mean and variance, so the characteristic function of $R-E[R]$ is a function of $w^\top\Sigma w$.
- A characteristic function of the form $\psi(w^\top\Sigma w)$ is that of an affine image of a spherically symmetric vector, which yields the representation.

## Depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Proof depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Chamberlain, A characterization of the distributions that imply mean-variance utility functions (1983)](https://doi.org/10.1016/0022-0531(83)90129-1)
