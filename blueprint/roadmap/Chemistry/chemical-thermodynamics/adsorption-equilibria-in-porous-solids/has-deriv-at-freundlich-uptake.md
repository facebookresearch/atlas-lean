# Has Deriv At freundlich Uptake

At `0 < C_e` the total uptake function has derivative `(K_F / n) * C_e ^ (1 / n - 1)`.
The physical model has `0 < K_F` and `0 < n`, but the derivative formula needs neither.
At `n = 0`, Lean takes `1 / 0 = 0`, so uptake is constant at `K_F` and its derivative is `0`
at every positive concentration.
