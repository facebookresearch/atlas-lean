# Birth Death Alpha

Kendall's extinction parameter `α(t)` for a linear birth–death process with
per-capita birth rate `lam` and death rate `mu`: for `lam ≠ mu`,
`mu * (exp ((lam - mu) * t) - 1) / (lam * exp ((lam - mu) * t) - mu)`, and
`lam * t / (1 + lam * t)` when `lam = mu`. For `lam, mu ≥ 0` and `t ≥ 0`,
starting from one individual, this is the probability of extinction by time `t`.
The formula is totalized to all real inputs: division by zero is zero, and the
`lam = mu` branch is the continuous limit of the general branch.
