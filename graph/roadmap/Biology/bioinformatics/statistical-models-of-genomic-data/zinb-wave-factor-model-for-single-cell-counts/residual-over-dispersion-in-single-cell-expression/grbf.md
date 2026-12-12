# Gaussian radial basis function

For a centre `m`, a width `h` and a point `x` of the
log-mean scale, `g(x) = exp(-½ ((x - m) / h)²)`. It takes values in `(0, 1]` and, for `h ≠ 0`,
equals `1` exactly at `x = m`; for `h = 0` division by zero gives `0`, so `g ≡ 1`.
