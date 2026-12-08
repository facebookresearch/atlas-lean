# Velocity

Longitudinal velocity in the moving frame. Physical use requires `|v| < c` and
`|u| ≤ c`, which make the denominator positive. Where `1 - u*v/c² = 0`, Lean's totalized
real division makes this formula return `0`.

The value is `velocity c v u = (u-v)/(1-u*v/c²)`, where `c > 0`.
