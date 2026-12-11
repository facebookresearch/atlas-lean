# Back-door identification by the encoded joint law

Fix a DAG with parent sets $\mathrm{pa}$
on $n$ variables with values in a finite nonempty set $\alpha$ carrying a measurable structure in
which singletons are measurable, a treatment $k$, an outcome $y \ne k$, an adjustment set $Z$ with
$y \notin Z$, a treatment value $a$ and an outcome value $v$. Consider the class of causal Bayesian
networks with this graph that satisfy the back-door criterion for $(k, y, Z)$ and the positivity
condition $P(X_k = a, Z = z) > 0$ whenever $P(Z = z) > 0$ (`backdoorClass pa k y Z a`), and observe
each network through its joint law as the measure $\sum_x P(x)\,\delta_x$ on assignments
(`weightLaw b.joint`). On this class, $P(X_y = v \mid \mathrm{do}(X_k = a))$ is identified by that
measure (`IsIdentifiedBy`): two networks in the class with the same joint-law measure give the same
value.
