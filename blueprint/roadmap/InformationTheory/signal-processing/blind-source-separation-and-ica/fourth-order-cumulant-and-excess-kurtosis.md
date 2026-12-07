# Fourth-order cumulant and excess kurtosis

The fourth-order cumulant of a real random variable with finite fourth moment measures departure from Gaussian tail shape, vanishing on every Gaussian law and separating sub-Gaussian from super-Gaussian distributions.

**Definition.** Let $Y$ be a real-valued random variable with finite fourth moment $\mathbb{E}[Y^4] < \infty$, mean $\mu = \mathbb{E}[Y]$, and variance $\sigma^2 = \operatorname{Var}(Y) = \mathbb{E}[(Y - \mu)^2]$. The **fourth-order cumulant** (or unnormalized **excess kurtosis**) of $Y$ is

$$
\kappa_4(Y) = \mathbb{E}\bigl[(Y - \mu)^4\bigr] - 3\,\bigl(\operatorname{Var}(Y)\bigr)^2.
$$

When $\sigma^2 > 0$, the scale-invariant **standardized excess kurtosis** is $\gamma_2(Y) = \kappa_4(Y) / \sigma^4$; when $Y$ has zero mean and unit variance, $\kappa_4(Y) = \gamma_2(Y) = \mathbb{E}[Y^4] - 3$. A distribution is called **sub-Gaussian** (platykurtic) if $\kappa_4(Y) < 0$, **mesokurtic** if $\kappa_4(Y) = 0$ (which holds for every Gaussian distribution $\mathcal{N}(\mu, \sigma^2)$), and **super-Gaussian** (leptokurtic) if $\kappa_4(Y) > 0$.

**Reference values (unit variance).** For $S \sim \operatorname{Uniform}(-\sqrt{3}, \sqrt{3})$, $\mathbb{E}[S^2] = 1$ and $\mathbb{E}[S^4] = 9/5$, so $\kappa_4(S) = -6/5 < 0$. For $S \sim \operatorname{Laplace}(0, 1/\sqrt{2})$ with density $\frac{1}{\sqrt{2}} e^{-\sqrt{2}|s|}$, $\mathbb{E}[S^2] = 1$ and $\mathbb{E}[S^4] = 6$, so $\kappa_4(S) = 3 > 0$. For $S \sim \mathcal{N}(0, 1)$, $\mathbb{E}[S^4] = 3$ and $\kappa_4(S) = 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 3.1, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 8.2.1, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
- A. Stuart and J. K. Ord, *Kendall's Advanced Theory of Statistics*, Vol. 1: *Distribution Theory*, 6th ed., Arnold, 1994, Sections 3.13–3.14.
