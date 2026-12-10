# The left-curtain transport plan is left-monotone

Let $\mu, \nu$ be probability measures with finite first moment and $\mu \preceq_C \nu$. The [left-curtain transport plan](left-curtain-transport-plan.md) $\pi_{lc}$ is [left-monotone](left-monotone-martingale-transport-plan.md).

## Depends on

- [The left-curtain transport plan](left-curtain-transport-plan.md)
- [Left-monotone martingale transport plans](left-monotone-martingale-transport-plan.md)

## Proof depends on

- [The variational lemma for martingale optimal transport](variational-lemma-for-martingale-optimal-transport.md)
- [The shadow of a measure](the-shadow-of-a-measure.md)
- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)
- [Jensen's inequality](../../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof

For $s, t \in \mathbb R$ let $c_{s,t}(x, y) = 1_{]-\infty, s]}(x) |y - t|$, which is nonnegative. For $\pi \in \Pi_M(\mu, \nu)$ let $\nu^\pi_s$ be the second marginal of $\pi$ restricted to $]-\infty, s] \times \mathbb R$, so that $\int c_{s,t}\,d\pi = \int |y - t|\,d\nu^\pi_s(y)$. Then $\nu^\pi_s \le \nu$, and for convex $\varphi$, Jensen's inequality for the conditional laws $\pi_x$ gives

$$\int \varphi\,d\nu^\pi_s = \int_{]-\infty, s]} \int \varphi\,d\pi_x\,d\mu(x) \ge \int_{]-\infty, s]} \varphi\,d\mu,$$

so $\mu|_{]-\infty, s]} \preceq_C \nu^\pi_s$. By [the shadow](the-shadow-of-a-measure.md), $S^\nu(\mu|_{]-\infty, s]}) \preceq_C \nu^\pi_s$, and since $\nu^{\pi_{lc}}_s$ is that shadow, $\int c_{s,t}\,d\pi_{lc} \le \int c_{s,t}\,d\pi$, with $\int c_{s,t}\,d\pi_{lc} \le \int |y - t|\,d\nu < \infty$. So $\pi_{lc}$ is optimal for every $c_{s,t}$.

For rational $s, t$, [the variational lemma](variational-lemma-for-martingale-optimal-transport.md) gives Borel sets $\Gamma_{s,t}$ of full $\pi_{lc}$-measure; let $\Gamma = \bigcap_{s, t \in \mathbb Q} \Gamma_{s,t}$. Suppose $(x, y^-), (x, y^+), (x', y') \in \Gamma$ with $x < x'$ and $y^- < y' < y^+$. Choose rational $s \in\, ]x, x'[$ and $t \in\, ]y', y^+[$, and $\lambda \in\, ]0, 1[$ with $y' = \lambda y^+ + (1 - \lambda) y^-$. The measure

$$\alpha = \lambda \delta_{(x, y^+)} + (1 - \lambda) \delta_{(x, y^-)} + \delta_{(x', y')}$$

 has the competitor

$$\alpha' = \lambda \delta_{(x', y^+)} + (1 - \lambda) \delta_{(x', y^-)} + \delta_{(x, y')}:$$

the marginals agree, and the conditional means at $x$ and at $x'$ are both $y'$. Only points with first coordinate $x \le s$ are charged by $c_{s,t}$, so $\int c_{s,t}\,d\alpha = \lambda |y^+ - t| + (1 - \lambda) |y^- - t|$ and $\int c_{s,t}\,d\alpha' = |y' - t|$. Since $y^- < t < y^+$, strict convexity of $|\cdot|$ across $0$ gives $\int c_{s,t}\,d\alpha' < \int c_{s,t}\,d\alpha$, contradicting the variational lemma for $\Gamma_{s,t} \supseteq \Gamma$. So $\Gamma$ is a monotonicity set for $\pi_{lc}$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Theorem 4.21 and its proof.
