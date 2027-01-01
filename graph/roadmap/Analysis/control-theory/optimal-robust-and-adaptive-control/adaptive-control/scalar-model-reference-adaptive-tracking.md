# Scalar model-reference adaptive tracking

Consider the plant $\dot x = \theta x + u$ with an unknown constant $\theta \in \mathbb{R}$, a bounded reference $r$ that is integrable on every interval $[0, T]$, the reference model $\dot x_m = -a_m x_m + r$ with $a_m > 0$, the control $u = -\hat\theta x - a_m x + r$, and the adaptation law $\dot{\hat\theta} = \gamma\, x\,(x - x_m)$ with $\gamma > 0$. Solutions are read in the Carathéodory sense: $x$, $x_m$ and $\hat\theta$ are absolutely continuous on every $[0, t]$ and satisfy the integral equations from $0$, equivalently the differential equations hold almost everywhere. Then for all initial values $x(0)$, $x_m(0)$, $\hat\theta(0)$, the closed loop has a unique such solution on $[0, \infty)$, all of $x$, $x_m$, $\hat\theta$ and $u$ are bounded, and the tracking error $e = x - x_m$ tends to $0$.

The classical setting of a bounded piecewise-continuous reference is the special case: such a reference is integrable on every $[0, T]$. The result does not claim that the estimate converges to $\theta$.

## Sources

- B. Farkas and S.-A. Wegner, ‘Variations on Barbălat’s lemma’, *American Mathematical Monthly* 123(8), 2016, <https://arxiv.org/abs/1411.1611> (the convergence lemma only).
