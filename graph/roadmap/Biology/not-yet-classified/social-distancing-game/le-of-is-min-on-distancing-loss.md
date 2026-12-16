# The best investment increases with $\Delta$

Let $\beta$ be a strictly convex
relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$ at every
$k \ge 0$, let $\Delta_1 \le \Delta_2$, and let $k_1 \ge 0$ and $k_2 \ge 0$ minimize
$k \mapsto k + \beta(k) \Delta_1$ and $k \mapsto k + \beta(k) \Delta_2$ (`distancingLoss`) over
$[0, \infty)$. Then $k_1 \le k_2$, and $k_1 < k_2$ when $\Delta_1 < \Delta_2$ and $k_2 > 0$.

## Sources

- derived here.
