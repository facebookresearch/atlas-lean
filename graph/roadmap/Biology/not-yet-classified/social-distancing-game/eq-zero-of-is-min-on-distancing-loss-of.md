# Zero investment at small prevalence or small value at stake

Let $\beta$ be a strictly
convex relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$
at every $k \ge 0$, let $b$, the prevalence $i$ and the value at stake $v$ be real with
$-\beta'(0) b i v \le 1$, and let $k \ge 0$ minimize $k \mapsto k + \beta(k) b i v$
(`distancingLoss`) over $[0, \infty)$. Then $k = 0$.

## Sources

- derived here.
