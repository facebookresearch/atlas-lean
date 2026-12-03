# The left-curtain coupling minimizes costs with strictly convex marginal cost

Let $\mu \preceq_C \nu$ be probability measures with finite first moment and $c(x, y) = h(y - x)$ with $h$ differentiable and $h'$ strictly convex, satisfying the sufficient integrability condition of the [martingale optimal transport problem](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md). Suppose some martingale transport plan from $\mu$ to $\nu$ has finite cost. Then every optimal plan of finite cost is the [left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md) $\pi_{lc}$. If moreover $h(z) \ge -K(1 + |z|)$ for some constant $K$, then $\pi_{lc}$ is the unique optimal plan.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)
- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)

## Proof depends on

- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)
- [Uniqueness of the left-monotone martingale coupling](../uniqueness-and-structure-of-the-left-curtain-coupling/uniqueness-of-the-left-monotone-coupling.md)
- [Existence of optimal martingale transport plans](../left-curtain-martingale-coupling/existence-of-optimal-martingale-transport-plans.md)

## Proof

*Every optimal plan of finite cost is $\pi_{lc}$.* Let $\pi$ be optimal with finite cost and $\Gamma$ a set given by the variational lemma. Suppose $(x, y^-), (x, y^+), (x', y') \in \Gamma$ with $x < x'$ and $y^- < y' < y^+$, and let $\lambda \in\, ]0, 1[$ with $y' = \lambda y^+ + (1 - \lambda) y^-$. The measure

$$\alpha = \lambda \delta_{(x, y^+)} + (1 - \lambda) \delta_{(x, y^-)} + \delta_{(x', y')}$$

 has the competitor

$$\alpha' = \lambda \delta_{(x', y^+)} + (1 - \lambda) \delta_{(x', y^-)} + \delta_{(x, y')},$$

and $\int c\,d\alpha > \int c\,d\alpha'$ is equivalent to $d(x) > d(x')$ for

$$d(t) = \lambda h(y^+ - t) + (1 - \lambda) h(y^- - t) - h(y' - t).$$

Now

$$d'(t) = h'(y' - t) - [\lambda h'(y^+ - t) + (1 - \lambda) h'(y^- - t)] < 0,$$

since $y' - t = \lambda (y^+ - t) + (1 - \lambda)(y^- - t)$ and $h'$ is strictly convex. So $d$ is strictly decreasing, $\alpha'$ is strictly cheaper, and this contradicts the variational lemma. Hence $\Gamma$ is a monotonicity set, $\pi$ is left-monotone, and $\pi = \pi_{lc}$ by the uniqueness theorem.


*Existence when $h(z) \ge -K(1 + |z|)$.* Then $c(x, y) = h(y - x) \ge -K(1 + |x| + |y|)$ and $c$ is continuous, so the [existence theorem](../left-curtain-martingale-coupling/existence-of-optimal-martingale-transport-plans.md) gives an optimal plan. Its cost is at most that of the plan of finite cost, so it is finite, and by the first part it is $\pi_{lc}$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 6, Theorem 6.1 and its proof, and Theorem 1.7 (stated in Section 1.3).
