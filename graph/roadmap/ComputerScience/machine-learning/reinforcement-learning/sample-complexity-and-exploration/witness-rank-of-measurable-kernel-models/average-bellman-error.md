# Average Bellman error of a measurable-kernel model

For a candidate model $M'$ with optimal
action value $Q_{M'}$, the expectation of $Q_{M'}(x, a) - r - Q_{M'}(y, \pi'(y))$ over the context
$x$, action $a$, reward $r$ and next context $y$ of the true environment, rolling in with `π` and
acting with the supplied `π'`.
