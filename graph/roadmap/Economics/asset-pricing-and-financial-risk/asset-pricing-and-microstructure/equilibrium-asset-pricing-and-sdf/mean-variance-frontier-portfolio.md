# Mean-variance frontier portfolio

A fully invested portfolio of risky assets with the smallest return variance among all fully invested portfolios with the same expected return. The frontier weights form an affine line in the two-dimensional span of $\Sigma^{-1}\mathbf{1}$ and $\Sigma^{-1}\mu$; this representation underlies mean-variance and beta pricing.

**Setting.** There are $n\ge2$ risky assets with gross returns $R=(R_1,\dots,R_n)^\top$ of finite variance, mean vector $\mu=E[R]$ and positive definite covariance matrix $\Sigma$, with $\mu$ not a multiple of $\mathbf{1}=(1,\dots,1)^\top$. A portfolio is a weight vector $w\in\mathbb{R}^n$ with $\mathbf{1}^\top w=1$, short sales allowed, and return $R_w=w^\top R$.

**Definition (Frontier portfolio).** A portfolio $w$ is a frontier portfolio if, with $\bar\mu=\mu^\top w$, it solves

$$
\min_{v\in\mathbb{R}^n}\ v^\top\Sigma v\quad\text{subject to}\quad\mathbf{1}^\top v=1,\ \mu^\top v=\bar\mu.
$$

With $A=\mathbf{1}^\top\Sigma^{-1}\mathbf{1}$, $B=\mathbf{1}^\top\Sigma^{-1}\mu$, $C=\mu^\top\Sigma^{-1}\mu$ and $D=AC-B^2$, one has $A>0$ and $D>0$ by the Cauchy-Schwarz inequality, and the unique solution for target $\bar\mu\in\mathbb{R}$ is the [minimum-variance portfolio for a target return](../../part-01/mean-variance-frontier/min-variance-portfolio.md) ([optimality](../../part-01/mean-variance-frontier/portfolio-variance-min-variance-portfoli.md), [uniqueness](../../part-01/mean-variance-frontier/exists-unique-min-variance.md)). Written out, with the [closed form of its variance](../../part-01/mean-variance-frontier/portfolio-variance-min-variance-portfoli-2.md), where the letters $A$ and $C$ are exchanged, it is

$$
w(\bar\mu)=\frac{C-B\bar\mu}{D}\,\Sigma^{-1}\mathbf{1}+\frac{A\bar\mu-B}{D}\,\Sigma^{-1}\mu,\qquad \operatorname{Var}(R_{w(\bar\mu)})=\frac{A\bar\mu^2-2B\bar\mu+C}{D}.
$$

**Conventions.** The global minimum-variance portfolio is $\Sigma^{-1}\mathbf{1}/A$, with mean $B/A$ and variance $1/A$. Frontier portfolios with $\bar\mu\ge B/A$ are called efficient. The frontier is exactly the set of fully invested portfolios in the span of $\Sigma^{-1}\mathbf{1}$ and $\Sigma^{-1}\mu$.

## Depends on

- [Minimum-variance portfolio for a target return](../../part-01/mean-variance-frontier/min-variance-portfolio.md)

## Proof depends on

- [Optimality of the minimum-variance portfolio](../../part-01/mean-variance-frontier/portfolio-variance-min-variance-portfoli.md)
- [Existence and uniqueness of the minimum-variance portfolio](../../part-01/mean-variance-frontier/exists-unique-min-variance.md)
- [Mean-variance frontier in closed form](../../part-01/mean-variance-frontier/portfolio-variance-min-variance-portfoli-2.md)

## Sources

- [Black, Capital market equilibrium with restricted borrowing (1972)](https://doi.org/10.1086/295472)
- [Roll, A critique of the asset pricing theory's tests Part I (1977)](https://doi.org/10.1016/0304-405x(77)90009-5)
