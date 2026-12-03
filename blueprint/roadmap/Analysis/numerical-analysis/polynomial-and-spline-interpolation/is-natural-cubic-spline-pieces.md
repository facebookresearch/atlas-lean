# Natural cubic spline pieces

For `n + 2` real knots `t` and real data `y`, this
holds of `n + 1` real polynomial pieces `p` when every piece has degree at most three,
every piece takes the prescribed values at both of its endpoint knots, adjacent pieces
have equal first and second derivatives at every interior knot, and the second
derivatives of the two outer pieces vanish at the endpoints. Value continuity at
interior knots is then automatic, since both incident pieces take the value `y` there
(cf. `isNaturalCubicSpline_iff`). These are the `4 * (n + 1)` linear conditions on the
`4 * (n + 1)` polynomial coefficients whose unique solvability is the content of the
equation count. See Doron Levy, *Introduction to Numerical Analysis*, §3.10.1,
(3.52)–(3.54) and (3.57).
