# Gul disappointment aversion representation

Gul's disappointment aversion weakens independence so that outcomes worse than a lottery's own value are reweighted by a single parameter $\beta$ (overweighted for $\beta > 0$, unchanged for $\beta = 0$, underweighted for $\beta < 0$), producing the simplest one-parameter extension of expected utility with betweenness.

**Setting.** Let $X = [m, M]$ with $m < M$ and let $u \colon X \to \mathbb{R}$ be continuous and strictly increasing, and $\beta > -1$. For a simple lottery $p$ on $X$, the disappointment-averse value $V(p)$ is the unique real $v$ solving

$$
\mathbb{E}_p u - v + \beta \sum_{x \colon u(x) < v} p(x)\bigl(u(x) - v\bigr) = 0.
$$

The left side is continuous and strictly decreasing in $v$ because $\beta > -1$, nonnegative at $v = \min u$ on the support and nonpositive at $v = \max u$ on the support, so $V(p)$ exists and is unique.

**Theorem (Gul 1991).** (i) A preference on simple lotteries on $X$ satisfies weak order, continuity, monotonicity and Gul's weak independence axiom if and only if it is represented by $V$ for some such $u$ and $\beta$; $u$ is unique up to a positive affine transformation and $\beta$ is unique. (ii) If $\beta \ge 0$ then $V(p) \le \mathbb{E}_p u$ for every $p$; if moreover $u$ is concave, the preference is weakly risk averse: the sure prize equal to the mean of $p$ is weakly preferred to $p$.

**Remarks.** Weak independence imposes independence only across mixtures that share an elation and disappointment decomposition with a common elation probability. $\beta = 0$ gives expected utility. Part (ii) follows because $V(p) - \mathbb{E}_p u = \beta \sum_{u(x) < V(p)} p(x)(u(x) - V(p)) \le 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Decompose each lottery into an elation part, with prizes at least as good as the lottery, and a disappointment part.
- Weak independence makes the preference linear within each family of lotteries with a common elation probability $\alpha$, giving value $\gamma(\alpha)\mathbb{E}_q u + (1 - \gamma(\alpha))\mathbb{E}_r u$.
- Consistency across families forces $\gamma(\alpha) = \alpha / (1 + (1 - \alpha)\beta)$, which is equivalent to the implicit equation.

## Sources

- [Gul, F. (1991). A theory of disappointment aversion. Econometrica 59, 667.](https://doi.org/10.2307/2938223)
