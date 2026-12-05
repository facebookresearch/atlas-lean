# Birth Death Beta

Kendall's offspring parameter `β(t)` for a linear birth–death process with
per-capita birth rate `lam` and death rate `mu`: for `lam ≠ mu`,
`lam * (exp ((lam - mu) * t) - 1) / (lam * exp ((lam - mu) * t) - mu)`, and
`lam * t / (1 + lam * t)` when `lam = mu`. For `lam, mu ≥ 0` and `t ≥ 0`,
starting from one individual, conditional on non-extinction the population at
time `t` is shifted-geometric with success probability `1 - β(t)`. Totalized as
in `birthDeathAlpha`.
