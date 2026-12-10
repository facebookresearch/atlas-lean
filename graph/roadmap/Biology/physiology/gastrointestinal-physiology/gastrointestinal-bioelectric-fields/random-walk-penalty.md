# Random Walk Penalty

The Gaussian random-walk penalty, including the initial squared norm:
$\sum_t \sum_k d_k(t)^2 = \|w(0)\|_2^2 + \sum_{t \ge 1} \|w(t) - w(t-1)\|_2^2$, where $d$ is the
temporal difference (`temporalDifference`).
