# Ross stronger risk aversion

Ross strengthened the Arrow–Pratt comparison so that it survives random initial wealth: a common bound on cross-wealth derivative ratios guarantees that the more risk-averse agent pays at least as much to remove a conditionally mean-zero risk.

**Setting.** Let $I$ be an open interval and $u_1, u_2 \colon I \to \mathbb{R}$ twice continuously differentiable with $u_k' > 0$ and $u_k'' < 0$. Say $u_1$ is *Ross more risk averse* than $u_2$ if there is $\lambda > 0$ with

$$
\frac{u_1''(x)}{u_2''(y)} \ge \lambda \ge \frac{u_1'(x)}{u_2'(y)} \quad \text{for all } x, y \in I.
$$

**Theorem (Ross 1981: stronger risk aversion).** If $u_1$ is Ross more risk averse than $u_2$, it pays at least as much to remove any conditionally mean-zero risk at the same random initial wealth, whenever both premia exist. Explicitly, let $X$ and $X+Z$ be supported in a compact subinterval of $I$, with $\mathbb{E}[Z\mid X]=0$. If $\pi_k$ satisfy $\mathbb{E}u_k(X+Z)=\mathbb{E}u_k(X-\pi_k)$ and $X-\pi_k\in I$ almost surely with finite expected utility, then $\pi_1\ge\pi_2$. The cross-point ratio condition is stronger than this same-wealth comparison.

**Remarks.** The denominators are nonzero because $u_2' > 0$ and $u_2'' < 0$. Taking $x = y$ shows that Ross's order implies the Arrow–Pratt order $-u_1''/u_1' \ge -u_2''/u_2'$; the converse fails.

## Depends on

- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)

## Proof depends on

None.

## Expansion

- With the constant $\lambda$ from the cross-point condition, set $\phi=u_1-\lambda u_2$. Its same-point inequalities give $\phi'\le0$ and $\phi''\le0$.
- Concavity gives $\pi_2\ge0$ and $\mathbb{E}\phi(X+Z)\le\mathbb{E}\phi(X)$ by conditional Jensen. As $\phi$ is nonincreasing, $\mathbb{E}\phi(X)\le\mathbb{E}\phi(X-\pi_2)$. Use the defining equality for $u_2$ and strict monotonicity of $u_1$ to obtain $\pi_1\ge\pi_2$.

## Sources

- [Ross, S. A. (1981). Some stronger measures of risk aversion in the small and the large with applications. Econometrica 49, 621.](https://doi.org/10.2307/1911515)
