# The left-curtain coupling minimizes the essential supremum of the displacement

Let $\mu \preceq_C \nu$ be probability measures with finite first moment. Then

$$\operatorname{ess\,sup}_{\pi_{lc}} (y - x) \le \operatorname{ess\,sup}_\pi (y - x)$$

for every martingale transport plan $\pi$ from $\mu$ to $\nu$, where $\pi_{lc}$ is the [left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md).

## Depends on

- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)

## Proof depends on

- [The left-curtain coupling minimizes costs with strictly convex marginal cost](left-curtain-coupling-minimizes-strictly-convex-marginal-costs.md)

## Proof

Fix $\pi$ with $M = \operatorname{ess\,sup}_\pi (y - x) < \infty$; otherwise there is nothing to prove. For $n \ge 1$ the cost $c_n(x, y) = e^{n(y - x)} \ge 0$ satisfies the sufficient integrability condition, $h_n(z) = e^{nz}$ has the strictly convex derivative $n e^{nz}$, and $\int c_n\,d\pi \le e^{nM} < \infty$. By the theorem on strictly convex marginal costs, $\pi_{lc}$ is optimal for $c_n$, so $\int c_n\,d\pi_{lc} \le e^{nM}$. Let $M' = \operatorname{ess\,sup}_{\pi_{lc}} (y - x)$ and suppose $M' > M$; choose $M < m < M'$. Then $\pi_{lc}(y - x > m) = p > 0$, so $\int c_n\,d\pi_{lc} \ge p\, e^{nm}$, and $p\, e^{nm} \le e^{nM}$ for all $n$ is impossible. Hence $M' \le M$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 6, Remark 6.2 (the source argues through the limit of $\frac1n \log \int e^{n(y - x)}\,d\pi$).
