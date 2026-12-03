# Cubic spline pieces

For `n + 2` real knots `t`, real data `y`, a real function
`s` and `n + 1` real polynomial pieces `p`, this holds when every piece has degree at
most three and agrees with `s` on its closed knot interval, `s` takes the value `y`
at every knot, and adjacent pieces have equal values and equal first and second
derivatives at every interior knot. See Doron Levy, *Introduction to Numerical
Analysis*, §3.10.1, (3.52)–(3.54).
