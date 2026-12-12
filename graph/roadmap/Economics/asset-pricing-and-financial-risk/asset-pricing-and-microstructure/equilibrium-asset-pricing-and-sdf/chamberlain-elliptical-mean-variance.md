# Chamberlain characterization of mean-variance distributions

With a riskless asset, the expected utility of every portfolio depends only on the mean and variance of its return, for every bounded continuous utility function, if the vector of risky returns is elliptically distributed, an affine image of a spherically symmetric random vector. The converse holds when the amount held in the riskless asset is free as well.

**Setting.** A one-period market with riskless gross return $R_f$ and $n\ge1$ risky returns $R=(R_1,\dots,R_n)^\top$ with finite second moments. Portfolio returns are $R_f+w^\top(R-R_f\mathbf{1})$ for $w\in\mathbb{R}^n$. Mean-variance utility holds if for every bounded continuous $u:\mathbb{R}\to\mathbb{R}$ there is a function $V_u$ with

$$
E\big[u(R_f+w^\top(R-R_f\mathbf{1}))\big]=V_u\big(E[R_f+w^\top(R-R_f\mathbf{1})],\operatorname{Var}(w^\top(R-R_f\mathbf{1}))\big)\qquad\text{for all }w\in\mathbb{R}^n.
$$

**Theorem (sufficiency; Chamberlain 1983).** Mean-variance utility holds if there are $m\in\mathbb{R}^n$, an $n\times k$ matrix $A$ and a spherically symmetric random vector $Y$ in $\mathbb{R}^k$ (its law invariant under orthogonal transformations) with

$$
R\overset{d}{=}m+AY.
$$

**Converse.** Let the amount in the riskless asset be free, so that the payoffs are $c+w^\top R$ with arbitrary $c\in\mathbb{R}$ and $w\in\mathbb{R}^n$. If for every bounded continuous $u$ the value $E[u(c+w^\top R)]$ depends only on the mean and the variance of $c+w^\top R$, then $R$ has this representation.

For an investor with increasing concave utility and finite expected utilities, portfolio choice then reduces to minimizing the variance at each attainable mean, cash included, when the covariance matrix is positive definite. This is not the fully invested risky [mean-variance frontier](mean-variance-frontier-portfolio.md): with independent normal returns of variance $1$ and means $2$ and $0$, $R_f=1$ and utility $-e^{-R}$, the optimal risky weights $(1,-1)$ sum to zero.

## Expansion

- Sufficiency: if $AY=0$ almost surely, then $R=m$ and every portfolio return equals its mean. Otherwise $0<E[Y_1^2]<\infty$, and $w^\top(R-m)\overset{d}{=}\|A^\top w\|\,Y_1$, so the law of each portfolio return depends only on its mean and on $\|A^\top w\|^2$, which is its variance divided by $E[Y_1^2]$.
- Necessity: taking $u$ ranging over bounded continuous functions shows that the law of $c+w^\top R$ depends only on its mean and variance. Let $\Sigma$ be the covariance matrix of $R$. If two vectors $w$ have the same value of $w^\top\Sigma w$, constants $c$ can be chosen for which the means agree too, so $w^\top(R-E[R])$ has the same law for both. Hence the characteristic function of $R-E[R]$ has the form $\psi(w^\top\Sigma w)$. If $\Sigma=0$, take $A=0$. Otherwise write $\Sigma=AA^\top$ with $A$ of full column rank $k$. Then $R-E[R]=AY$ almost surely with $Y=(A^\top A)^{-1}A^\top(R-E[R])$, and $Y$ has the characteristic function $\psi(\|s\|^2)$, $s\in\mathbb{R}^k$, so it is spherically symmetric.
- With the budget constraint of the setting, where the riskless holding is $1-w^\top\mathbf{1}$, the converse fails. With $R_f=1$ and one risky return $R=2$ with probability $1/4$ and $R=0$ otherwise, the mean $1-w/2$ of a portfolio return determines $w$, so mean-variance utility holds although $R$ is not elliptically distributed.

## Depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Proof depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Chamberlain, A characterization of the distributions that imply mean-variance utility functions (1983)](https://doi.org/10.1016/0022-0531(83)90129-1)
