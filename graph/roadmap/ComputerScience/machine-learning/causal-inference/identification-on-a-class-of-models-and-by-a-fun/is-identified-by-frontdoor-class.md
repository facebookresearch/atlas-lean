# Front-door identification by the encoded joint law

Fix a graph on $n$ ordered nodes, a
finite nonempty value set $\alpha$ carrying a measurable structure in which singletons are
measurable, a treatment node $k$, an outcome node $y \ne k$, a mediator set $M$ containing neither
$k$ nor $y$, and values $a$, $v$. Consider the class of causal Bayesian networks with this graph
that satisfy the front-door criterion for $(k, y, M)$ and the positivity condition
$P(X_k = a', X_M = m) > 0$ for all $a'$ and $m$ (`frontdoorClass pa k y M`), and observe each
network through its joint law as the measure $\sum_x P(x)\,\delta_x$ on assignments
(`weightLaw b.joint`). On this class, $P(X_y = v \mid \mathrm{do}(X_k = a))$ is identified by that
measure (`IsIdentifiedBy`): any two networks in the class with the same joint-law measure give it
the same value.
