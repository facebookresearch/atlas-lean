# Is Target Solution

For `k` scalar trajectories $z_i$ of orders $n_i$, a map `G` from states to $\mathbb{R}^k$ and
an input `u`: classical solutions on $[0, \infty)$ of the coupled system
$z_i^{(n_i)} = G(\mathrm{jet}\,k\,n\,z)_i + u_i$: at every $t \ge 0$, each derivative of $z_i$ of
order $j < n_i$ has the derivative of order $j + 1$ as its derivative within $[0, \infty)$ (a right
derivative at zero), and the derivative of order $n_i$ at $t$ equals
$G(\mathrm{jet}\,k\,n\,z\,t)_i + u(t)_i$.
