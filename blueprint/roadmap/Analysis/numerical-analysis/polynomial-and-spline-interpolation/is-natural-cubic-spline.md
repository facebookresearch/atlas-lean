# Natural cubic spline

For `n + 2` real knots `t` and real data `y`, `s` is a
natural cubic spline if the knots are strictly increasing and there are `n + 1`
real polynomial pieces of degree at most three (including the zero polynomial).
On each closed interval between consecutive knots, `s` agrees with its piece.
It takes the value `y` at each knot, and at each interior knot the adjacent pieces
have equal values and equal first and second derivatives. At each outer endpoint,
the second derivative of its incident piece is zero. For one piece there are no
join conditions. Nothing is required of `s` outside the outer knot interval.
See Doron Levy, *Introduction to Numerical Analysis*, §3.10.1, (3.52)–(3.54) and (3.57).
