# Zero investment below the threshold

Let $\beta$ be a strictly convex relative risk
(`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$ at every $k \ge 0$, let
$\Delta$ be real, and let $k \ge 0$ minimize $k \mapsto k + \beta(k) \Delta$ (`distancingLoss`)
over $[0, \infty)$. Then $k = 0$ exactly when $-\beta'(0) \Delta \le 1$, and otherwise
$-\beta'(k) \Delta = 1$.

Source's version: when $\sigma$ is differentiable, decreasing and strictly convex, the
equilibrium investment $c^*$ is uniquely defined by $c^* = 0$ if $-\sigma'(0) I (1 + V_S) \le 1$
and by $-\sigma'(c^*) I (1 + V_S) = 1$ otherwise (Eq. (14)).

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (14).
