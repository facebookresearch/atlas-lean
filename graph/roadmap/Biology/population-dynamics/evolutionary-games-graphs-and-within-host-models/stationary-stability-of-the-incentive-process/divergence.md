# Divergence

The **divergences** `D̂_d(x, y)`: `½ ∑_i (x_i - y_i)²` for `d = 0`, the relative entropy
`∑_i x_i (log x_i - log y_i)` for `d = 1` (`MathlibExt.Biology.Dynamics.Replicator.relEntropy`,
with `log 0 = 0` and `log x = log |x|`), and
`(1 / (1 - d)) ∑_i ((x_i ^ (2 - d) - y_i ^ (2 - d)) / (2 - d) - y_i ^ (1 - d) (x_i - y_i))` for
every other real `d`. The powers are real powers, with `0 ^ 0 = 1`, `0 ^ r = 0` for `r ≠ 0` and
`x ^ r = |x| ^ r cos(π r)` for `x < 0`, and a quotient by `0` is `0`, so at `d = 2` the first
quotient in each term is `0`.

## Sources

- introduced here, for the distance functions of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 3, Eq. (6), stated there for probability distributions and `0 ≤ d ≤ 1`.
