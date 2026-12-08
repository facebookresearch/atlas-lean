# Count Cusum

The count CUSUM with reference value `k`: `C 0 = 0` and
`C (n + 1) = max 0 (C n + y n - k)`. Coordinate `y n` is the source observation `y_{n+1}`, so
the statistic at time `n` uses the first `n` observations.
