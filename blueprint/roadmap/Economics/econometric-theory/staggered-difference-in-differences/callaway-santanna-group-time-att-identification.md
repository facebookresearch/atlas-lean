# Callaway–Sant'Anna identification of group-time average treatment effects

Under irreversible staggered adoption, no anticipation, and cohort parallel trends, every group-time average treatment effect $\operatorname{ATT}(g, t)$ for $t \ge g$ is nonparametrically identified by comparing cohort $g$'s outcome change from $g - 1$ to $t$ against the never-treated or not-yet-treated control group.

Consider a [staggered-adoption panel design](staggered-adoption-panel-and-parallel-trends.md) satisfying no anticipation and parallel trends with respect to the never-treated group $G_i = \infty$ (with $\mathbb{P}(G_i = g) > 0$ and $\mathbb{P}(G_i = \infty) > 0$).

**Theorem (Callaway–Sant'Anna 2021, Theorem 1).** For every finite adoption cohort $g \in \{2, \dots, T\}$ and every post-treatment period $t \ge g$, the group-time average treatment effect $\operatorname{ATT}(g, t)$ is uniquely identified from the observed data distribution by

$$
\operatorname{ATT}(g, t) = \mathbb{E}\bigl[Y_{it} - Y_{i, g - 1} \mid G_i = g\bigr] - \mathbb{E}\bigl[Y_{it} - Y_{i, g - 1} \mid G_i = \infty\bigr].
$$

**Proof sketch.** For $t \ge g$, $Y_{it} = Y_{it}(g)$ when $G_i = g$, while $\mathbb{E}[Y_{i, g - 1} \mid G_i = g] = \mathbb{E}[Y_{i, g - 1}(\infty) \mid G_i = g]$ by no anticipation. Therefore

$$
\mathbb{E}\bigl[Y_{it} - Y_{i, g - 1} \mid G_i = g\bigr] = \operatorname{ATT}(g, t) + \mathbb{E}\bigl[Y_{it}(\infty) - Y_{i, g - 1}(\infty) \mid G_i = g\bigr].
$$

Summing the one-step parallel-trends identity from $s = g$ to $t$ equates the untreated trend for cohort $g$ to $\mathbb{E}[Y_{it} - Y_{i, g - 1} \mid G_i = \infty]$, and subtracting yields the identity.

## Depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)

## Proof depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)

## Expansion

Derived here, not stated by the cited sources: if not-yet-treated parallel trends holds for all $g \le s \le t$ with $\mathbb{P}(G_i > t) > 0$,

$$
\mathbb{E}\bigl[\Delta Y_{is}(\infty) \mid G_i = g\bigr] = \mathbb{E}\bigl[\Delta Y_{is}(\infty) \mid G_i > t\bigr],
$$

then the same formula holds with $G_i = \infty$ replaced by $G_i > t$, by the same telescoping. Callaway and Sant'Anna's Theorem 1(ii) states the not-yet-treated case under their Assumption 5 in full.

## Sources

- Brantly Callaway and Pedro H. C. Sant’Anna, "Difference-in-Differences with multiple time periods", *Journal of Econometrics* 225(2):200–230, 2021, [doi:10.1016/j.jeconom.2020.12.001](https://doi.org/10.1016/j.jeconom.2020.12.001), Section 2.2, Theorem 1 (pp. 205–207).
