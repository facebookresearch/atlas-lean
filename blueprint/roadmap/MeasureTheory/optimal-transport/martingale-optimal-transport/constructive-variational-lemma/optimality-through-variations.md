# Optimality through variations

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, $c$ a cost satisfying the sufficient integrability condition, and $\alpha$ a martingale transport plan from $\mu$ to $\nu$ of finite cost. Then $\alpha$ is optimal if and only if $\int c\,d\sigma \le 0$ for every [variation](variations-of-martingale-transport-plans.md) $\sigma$ with $\sigma^+ \le \alpha$ and $\int |c|\,d|\sigma| < \infty$.

The page assumes that $\alpha$ has finite cost and tests only variations with $\int |c|\,d|\sigma| < \infty$, so that every integral is finite; the source states the equivalence for a cost satisfying the sufficient integrability condition.

## Depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof

If $\sigma \in V$ with $\sigma^+ \le \alpha$, then $\beta = \alpha - \sigma \ge 0$ has the marginals of $\alpha$ and the conditional means of $\alpha$, so it is a martingale transport plan from $\mu$ to $\nu$, and $\int c\,d\beta = \int c\,d\alpha - \int c\,d\sigma$; optimality of $\alpha$ gives $\int c\,d\sigma \le 0$. Conversely, let $\beta$ be any martingale plan from $\mu$ to $\nu$ with finite cost (plans of infinite cost are not cheaper) and $\sigma = \alpha - \beta$. Its marginals vanish, the second marginal of $|\sigma| \le \alpha + \beta$ has finite first moment, and for almost every $x$ the measure $\sigma_x$ is a difference of two probability measures with barycenter $x$ (after the change of reference measure), so its positive and negative parts have equal mass and equal first moments, hence the same mean. So $\sigma \in V$, $\sigma^+ \le \alpha$, $\int |c|\,d|\sigma| \le \int |c|\,d(\alpha + \beta) < \infty$ by the sufficient integrability condition and the finiteness of both costs, and $\int c\,d\alpha - \int c\,d\beta = \int c\,d\sigma \le 0$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, the equivalence of (1) and (2) before Theorem B.4.
