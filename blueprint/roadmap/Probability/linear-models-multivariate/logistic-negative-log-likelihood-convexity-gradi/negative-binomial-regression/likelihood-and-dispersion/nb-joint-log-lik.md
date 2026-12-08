# Joint negative binomial regression log-likelihood

For a design $X$, offset $o$ and counts
$y$, the joint log-likelihood in $(\beta, \theta)$ is
$\sum_i\big(c_i + y_i\eta_i - (y_i + \theta)\log(\theta + e^{\eta_i})\big)$ with $\eta = X\beta + o$
and $c_i = \sum_{j < y_i}\log(\theta + j) - \log y_i! + \theta\log\theta$, each summand being the
negative binomial log mass function in shape and linear predictor (see `nbLogPmf`) at $\theta$,
$y_i$ and $\eta_i$.
