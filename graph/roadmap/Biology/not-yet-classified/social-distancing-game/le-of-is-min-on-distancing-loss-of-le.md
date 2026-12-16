# The best investment increases with prevalence and with the value at stake

Let $\beta$
be a strictly convex relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within
$[0, \infty)$ at every $k \ge 0$, let $b \ge 0$, let $0 \le i_1 \le i_2$ be prevalences and
$0 \le v_1 \le v_2$ values at stake, and let $k_1 \ge 0$ and $k_2 \ge 0$ minimize
$k \mapsto k + \beta(k) b i_1 v_1$ and $k \mapsto k + \beta(k) b i_2 v_2$ (`distancingLoss`)
over $[0, \infty)$. Then $k_1 \le k_2$.

## Sources

- derived here.
