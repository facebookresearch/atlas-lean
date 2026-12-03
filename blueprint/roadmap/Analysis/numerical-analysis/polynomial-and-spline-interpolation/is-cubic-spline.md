# Cubic spline

For `n + 2` real knots `t` and real data `y`, `s` is a cubic
spline when the knots are strictly increasing and some degree-at-most-three polynomial
pieces agree with `s` on the closed knot intervals, interpolate `y` at the knots, and
match through the second derivatives at the interior knots. Nothing is required of `s`
outside the outer knot interval. See Doron Levy, *Introduction to Numerical Analysis*,
§3.10.1, (3.52)–(3.54).
