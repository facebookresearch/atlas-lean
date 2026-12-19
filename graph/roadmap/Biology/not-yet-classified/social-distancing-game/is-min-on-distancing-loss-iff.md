# The minimizers of the expected loss

Let $\beta$ be a relative risk (`IsRelativeRisk`)
with derivative $\beta'(k)$ within $[0, \infty)$ at every $k \ge 0$, and let $\Delta$ be real.
Then $k \ge 0$ minimizes $k \mapsto k + \beta(k) \Delta$ (`distancingLoss`) over $[0, \infty)$
exactly when $k = 0$ and $-\beta'(0) \Delta \le 1$, or $k > 0$ and $-\beta'(k) \Delta = 1$.

Source's version: when $\sigma$ is differentiable, decreasing and strictly convex, the
equilibrium investment $c^*$ is uniquely defined by $c^* = 0$ if $-\sigma'(0) I (1 + V_S) \le 1$
and by $-\sigma'(c^*) I (1 + V_S) = 1$ otherwise (Eq. (14)).

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (14).
