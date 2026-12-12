# Piecewise criterion for a natural cubic spline

For `n + 2` real knots and
real data, `s` is a natural cubic spline exactly when the knots are strictly increasing
and there are degree-at-most-three polynomial pieces that agree with `s` on the closed
knot intervals, interpolate the prescribed data at both ends of each piece, match first
and second derivatives at the interior knots, and have zero second derivative at the
outer endpoints.
