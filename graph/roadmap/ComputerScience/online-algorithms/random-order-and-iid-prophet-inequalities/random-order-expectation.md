# Random Order Expectation

The expected reward of a random-order rule `τ`: for each arrival order `π`, integrate the
reward `stoppingReward π (τ (π, x)) x` against the reward law `μ`, then take the arithmetic mean
of these integrals over all `(n + 1)!` orders, each with weight `1 / (n + 1)!`.
