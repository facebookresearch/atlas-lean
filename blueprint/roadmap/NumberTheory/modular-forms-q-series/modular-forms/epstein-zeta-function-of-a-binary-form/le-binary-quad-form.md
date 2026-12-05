# $Q_z$ is positive definite

For $z = x + iy$ with $y > 0$,
$Q_z(m, n) \ge \frac{r(z)^2}{2y}(m^2 + n^2)$, where $r(z) = \min(y, y/|z|) > 0$ is Mathlib's
`EisensteinSeries.r` (positive by `EisensteinSeries.r_pos`), and the bound comes from Mathlib's
`EisensteinSeries.r_mul_max_le`.
